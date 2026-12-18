#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -x .lake/toolchain/bin/lake ]; then
  PATH="$PWD/.lake/toolchain/bin:$PATH"
  export PATH
fi
case ${1-} in
  '') SEPARATED_GMM_REQUIRE_MAIN=0 ;;
  --require-main) SEPARATED_GMM_REQUIRE_MAIN=1 ;;
  *) echo 'Usage: ./verify.sh [--require-main]' >&2; exit 2 ;;
esac
export SEPARATED_GMM_REQUIRE_MAIN
lean --version
for source in SeparatedGMM/*.lean; do
  name=${source##*/}
  module=SeparatedGMM.${name%.lean}
  if ! grep -Fqx "import $module" SeparatedGMM.lean; then
    echo "Proof module missing from SeparatedGMM.lean: $module" >&2
    exit 1
  fi
done
lake build
lake env lean Audit.lean
