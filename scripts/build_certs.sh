#!/usr/bin/env bash
# Compila los módulos de certificado (ErdosLean/*/Chunk*.lean) de N en N.
# Cada proceso de Lean con Mathlib importado ocupa varios GB; un `lake build` normal los lanzaría
# todos a la vez y el runner se queda sin memoria.
set -euo pipefail
n="${1:-2}"
find ErdosLean -path '*/Chunk*.lean' | sort -V | sed 's|/|.|g; s|\.lean$||' |
  xargs -n "$n" lake build
