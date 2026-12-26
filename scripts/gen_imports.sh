#!/bin/sh
# The `import all` lines of the audit and of the generator of the Challenge: one line per module of
# the library and of the package SetModel, and with --solution also the Solution.
cd "$(dirname "$0")/.." || exit 1
{ find Larson2012 -name '*.lean'; [ "$1" = --solution ] && echo Larson2012/Solution.lean
  (cd .lake/packages/SetModel && find SetModel -name '*.lean'); } |
  sed 's/\.lean$//; s#/#.#g; s/^/import all /' | LC_ALL=C sort
