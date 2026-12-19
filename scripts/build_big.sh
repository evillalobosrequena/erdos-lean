#!/usr/bin/env bash
# Compila un certificado v3 (scripts/gen_big.py) de N módulos en N. Reanudable: lake no
# recompila lo que ya está hecho.  Uso: bash scripts/build_big.sh NOMBRE [N]
set -euo pipefail
name="$1"; n="${2:-8}"
find "ErdosLean/$name" -name 'M*.lean' | sort -V | sed 's|/|.|g; s|\.lean$||' |
  xargs -n "$n" lake build
find "ErdosLean/$name" -name 'G*.lean' | sort -V | sed 's|/|.|g; s|\.lean$||' |
  xargs -n "$n" lake build
lake build "ErdosLean.$name"
