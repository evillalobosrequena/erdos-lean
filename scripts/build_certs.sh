#!/usr/bin/env bash
# Compila los módulos de certificado ErdosLean/<DIR>/Chunk*.lean de N en N.
# Uso: bash scripts/build_certs.sh N DIR   (p. ej. `2 Upto1e10`)
# Cada proceso de Lean con Mathlib importado ocupa varios GB; un `lake build` normal los lanzaría
# todos a la vez y la máquina se queda sin memoria.
set -euo pipefail
n="${1:-2}"
dir="${2:-*}"
find ErdosLean -path "ErdosLean/$dir/Chunk*.lean" | sort -V | sed 's|/|.|g; s|\.lean$||' |
  xargs -n "$n" lake build
