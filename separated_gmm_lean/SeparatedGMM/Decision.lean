import SeparatedGMM.Statement

/-! Measurability for the actual bounded instruction interpreter on product tapes. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.Decision
open Machine

private def shell {X : Type*} (s : State) (r : X → ℕ → ℝ) (o : X → List ℝ) (x : X) : State :=
  {s with reals := r x, outputRev := o x}

private def tape {d n : ℕ} (x : History d n) : Tape d n := ⟨x.1,x.2⟩

private def accepted (target : List ℝ → Prop) : Option (List ℝ) → Prop
  | none => False
  | some w => target w

private theorem split_event {X : Type*} [MeasurableSpace X]
    (p q r : X → Prop) [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x})
    (hr : MeasurableSet {x | r x}) : MeasurableSet {x | if p x then q x else r x} := by
  convert (hp.inter hq).union (hp.compl.inter hr) using 1
  ext x
  by_cases h : p x <;> simp [h]

private theorem measurable_writes {X : Type*} [MeasurableSpace X] {r : X → ℕ → ℝ}
    (hr : ∀ j, Measurable fun x ↦ r x j) (i : ℕ) {v : X → ℝ} (hv : Measurable v) (j : ℕ) :
    Measurable fun x ↦ write (r x) i (v x) j := by
  by_cases h : j = i
  · simpa [write, h] using hv
  · simpa [write, h] using hr j

/-- On each fixed-length word space, the word predicate pulls back to a Borel set. -/
def BorelWords (target : List ℝ → Prop) : Prop :=
  ∀ m : ℕ, MeasurableSet {v : Fin m → ℝ | target (List.ofFn v)}

private def measuredBuffer {X : Type*} [MeasurableSpace X] (o : X → List ℝ) : Prop :=
  ∃ (m : ℕ) (f : X → Fin m → ℝ), Measurable f ∧ ∀ x, (o x).reverse = List.ofFn (f x)

private theorem empty_buffer {X : Type*} [MeasurableSpace X] :
    measuredBuffer (fun _ : X ↦ []) :=
  ⟨0, fun _ _ ↦ 0, measurable_const, fun _ ↦ rfl⟩

private theorem emit_buffer {X : Type*} [MeasurableSpace X] {o : X → List ℝ} {v : X → ℝ}
    (ho : measuredBuffer o) (hv : Measurable v) :
    measuredBuffer (fun x ↦ v x :: o x) := by
  obtain ⟨m, f, hf, he⟩ := ho
  refine ⟨m + 1, fun x ↦ Fin.lastCases (v x) (f x), measurable_pi_lambda _ ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using hv
    · simpa using (measurable_pi_apply i).comp hf
  · intro x
    simp only [List.reverse_cons, he, List.ofFn_succ_last, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem runFrom_event {d n : ℕ} (P : Program) (input : List Bool)
    (target : List ℝ → Prop) (ht : BorelWords target) (steps : ℕ) (credit : ℕ) (s : State)
    (r : History d n → ℕ → ℝ) (o : History d n → List ℝ)
    (hr : ∀ j, Measurable fun x ↦ r x j) (ho : measuredBuffer o) :
    MeasurableSet {x | accepted target
      (runFrom P input (tape x) steps credit (shell s r o x))} := by
  classical
  induction steps generalizing credit s r o with
  | zero => simp [runFrom, accepted]
  | succ steps ih =>
    cases fetch : P[s.pc]? with
    | none => simp [runFrom, shell, fetch, accepted]
    | some op =>
      by_cases expensive : op.charge d > credit
      · simp [runFrom, shell, fetch, expensive, accepted]
      simp only [runFrom, shell, fetch, Option.bind_eq_bind, Option.bind_some, if_neg expensive]
      let adv := {s with pc := s.pc + 1}
      let rem := credit - op.charge d
      have pure (s' : State) := ih rem s' r o hr ho
      have putR (i : ℕ) (v : History d n → ℝ) (hv : Measurable v) :=
        ih rem adv (fun x ↦ write (r x) (s.ints i) (v x)) o (measurable_writes hr _ hv) ho
      cases op with
      | iconst i v => exact pure {adv with ints := write s.ints i v}
      | icopy i j => exact pure {adv with ints := write s.ints i (s.ints j)}
      | iread i j => exact pure {adv with ints := write s.ints i (s.ints (s.ints j))}
      | iwrite i j => exact pure {adv with ints := write s.ints (s.ints i) (s.ints j)}
      | inc i => exact pure {adv with ints := write s.ints i (s.ints i+1)}
      | dec i => exact pure {adv with ints := write s.ints i (s.ints i-1)}
      | jump l => exact pure {s with pc := l}
      | jumpZero i l =>
        by_cases h : s.ints i = 0
        · simpa [step,h] using pure {s with pc := l}
        · simpa [step,h] using pure adv
      | input i =>
        exact pure {adv with ints := write s.ints i (if input[s.inputPos]?.getD false then 1 else 0), inputPos := s.inputPos+1}
      | literal i a => exact putR i _ measurable_const
      | copy i j => exact putR i _ (hr (s.ints j))
      | add i j k => exact putR i _ ((hr (s.ints j)).add (hr (s.ints k)))
      | sub i j k => exact putR i _ ((hr (s.ints j)).sub (hr (s.ints k)))
      | mul i j k => exact putR i _ ((hr (s.ints j)).mul (hr (s.ints k)))
      | div i j k =>
        let guard (x : History d n) := r x (s.ints k) = 0
        have hg : MeasurableSet {x | guard x} := (hr (s.ints k)) (measurableSet_singleton 0)
        have v := putR i _ ((hr (s.ints j)).div (hr (s.ints k)))
        apply (split_event guard (fun _ ↦ False) _ hg (by simp) v).congr ?_
        ext x
        by_cases h : guard x <;> dsimp only [guard] at h <;> simp [guard, step, h, accepted, adv, shell, rem]
      | sqrt i j =>
        let guard (x : History d n) := r x (s.ints j) < 0
        have hg : MeasurableSet {x | guard x} := (hr (s.ints j)) measurableSet_Iio
        have v := putR i _ ((hr (s.ints j)).sqrt)
        apply (split_event guard (fun _ ↦ False) _ hg (by simp) v).congr ?_
        ext x
        by_cases h : guard x <;> dsimp only [guard] at h <;> simp [guard, step, h, accepted, adv, shell, rem]
        exact fun _ ↦ le_of_not_gt h
      | jumpLE i j l =>
        let guard (x : History d n) := r x (s.ints i) ≤ r x (s.ints j)
        have hg : MeasurableSet {x | guard x} := measurableSet_le (hr _) (hr _)
        apply (split_event guard _ _ hg (pure {s with pc := l}) (pure adv)).congr ?_
        ext x
        by_cases h : guard x <;> dsimp only [guard] at h <;> simp [guard, step, h, adv, shell, rem]
      | sample i =>
        by_cases h : s.samples < n
        · let b (x : History d n) (j : ℕ) := if s.ints i ≤ j then
            if hj : j - s.ints i < d then x.1 ⟨s.samples,h⟩ ⟨j-s.ints i,hj⟩ else r x j
            else r x j
          have hb (j : ℕ) : Measurable fun x ↦ b x j := by
            dsimp [b]
            split
            · split
              · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
              · exact hr _
            · exact hr _
          simpa [step, h, b, tape] using ih rem {adv with samples := s.samples+1} b o hb ho
        · simp [step, h, accepted]
      | coin i =>
        by_cases h : s.coins < n
        · let guard (x : History d n) := x.2 ⟨s.coins,h⟩ = true
          have hm : Measurable (fun x : History d n ↦ x.2 (⟨s.coins,h⟩ : Fin n)) :=
            (measurable_pi_apply _).comp measurable_snd
          have hg : MeasurableSet {x | guard x} := hm (measurableSet_singleton true)
          have branch (v : ℕ) := pure {adv with ints := write s.ints i v, coins := s.coins+1}
          apply (split_event guard _ _ hg (branch 1) (branch 0)).congr ?_
          ext x
          by_cases hh : guard x <;> dsimp only [guard] at hh <;> simp [guard, step, tape, h, hh, adv, shell, rem]
        · simp [step, h, accepted]
      | emit j =>
        apply ih rem adv r (fun x ↦ r x (s.ints j) :: o x) hr
        exact emit_buffer ho (hr _)
      | halt =>
        obtain ⟨m, f, hf, he⟩ := ho
        simpa [step, accepted, he] using hf (ht m)

/-- The bounded interpreter pulls back every predicate which is Borel on all
fixed-length word spaces to a measurable event in its actual product tape. -/
theorem output_test_measurable (P : Program) (k d s R t n : ℕ)
    (target : List ℝ → Prop) (ht : BorelWords target) :
    MeasurableSet {h | ∃ w, output P k d s R t n h = some w ∧ target w} := by
  have h := runFrom_event (d := d) (n := n) P (unaryInput k d s R t) target ht n n {}
    (fun _ _ ↦ 0) (fun _ ↦ []) (fun _ ↦ measurable_const) empty_buffer
  apply h.congr
  ext x
  change accepted target (output P k d s R t n x) ↔ _
  cases he : output P k d s R t n x <;> simp [accepted, he]

/-- The actual emitted vector belongs to a given Borel set on a prescribed
length stratum. A fault or an output of any other length is rejected. -/
theorem output_region_measurable (P : Program) (k d s R t n m : ℕ)
    (A : Set (Fin m → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet {h | ∃ v ∈ A, output P k d s R t n h = some (List.ofFn v)} := by
  let target (w : List ℝ) := ∃ v ∈ A, w = List.ofFn v
  have ht : BorelWords target := by
    intro j
    by_cases hj : j = m
    · subst j
      simpa [target, List.ofFn_inj] using hA
    · have hn (u : Fin j → ℝ) (v : Fin m → ℝ) : List.ofFn u ≠ List.ofFn v := by
        intro e
        exact hj (by simpa using congrArg List.length e)
      simp [target, hn]
  apply (output_test_measurable P k d s R t n target ht).congr
  ext x
  constructor
  · rintro ⟨w, hw, v, hv, rfl⟩
    exact ⟨v, hv, hw⟩
  · rintro ⟨v, hv, hw⟩
    exact ⟨_, hw, v, hv, rfl⟩

/-- Every bounded program has a measurable halting event. -/
theorem halting_measurable (P : Program) (k d s R t n : ℕ) :
    MeasurableSet {h | (output P k d s R t n h).isSome = true} := by
  have h := output_test_measurable P k d s R t n (fun _ ↦ True) (fun _ ↦ by simp)
  apply h.congr
  ext x
  cases he : output P k d s R t n x <;> simp [he]

/-- A fixed emitted string has a measurable preimage in the product tape. -/
theorem output_eq_measurable (P : Program) (k d s R t n : ℕ) (w : List ℝ) :
    MeasurableSet {h | output P k d s R t n h = some w} := by
  simpa using output_region_measurable P k d s R t n w.length {w.get} (measurableSet_singleton _)

end SeparatedGMM.Decision
