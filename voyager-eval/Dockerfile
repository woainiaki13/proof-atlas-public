# Air-gapped evaluation container for Proof Atlas Voyager Eval
# Build-time fetches elan, Lean 4.36.0, and pinned Mathlib 4 `.olean` caches so
# evaluation runtime executes with ZERO outbound network access.
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
ENV ELAN_HOME=/root/.elan
ENV PATH="/root/.elan/bin:${PATH}"

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    git \
    python3 \
    python3-pip \
    python3-venv \
    && rm -rf /var/lib/apt/lists/*

# Install elan and pin Lean 4.36.0 (matching number-theory/lean-toolchain)
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0

# Optional Python scientific stack for HiGHS LP/MILP exact-rational certification checks
RUN python3 -m pip install --no-cache-dir --break-system-packages numpy scipy

WORKDIR /workspace/proof-atlas-public
COPY . .

# Pre-warm Mathlib 4 .olean cache at build time so eval runtime is 100% offline
RUN cd /workspace/proof-atlas-public/number-theory && lake exe cache get

# Build-time integrity check: verify SHA-256 spec manifest and static escape-hatch gate
RUN python3 voyager-eval/eval_harness.py --check-manifest --audit-static

# Default runtime command: run full deterministic offline Lean 4.36 kernel verification
ENTRYPOINT ["python3", "voyager-eval/eval_harness.py"]
CMD ["--check-manifest", "--audit-static", "--verify-lean", "--tier", "tier1_u4_lemmas"]
