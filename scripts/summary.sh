#!/usr/bin/env bash
# Genera el resumen Markdown del job (GitHub Step Summary) a partir de build.txt y axioms.txt.
set -u
ax=axioms.txt
[ -f "$ax" ] || : > "$ax"
modulos=$(find ErdosLean -name '*.lean' | wc -l)
jobs=$(grep -oE 'Build completed successfully \(([0-9]+) jobs\)' build.txt 2>/dev/null | grep -oE '[0-9]+' | tail -1)
total=$(grep -cE '^(OK|SORRY|PENDIENTE) ' "$ax")
estandar=$(grep -cE '^OK [^ ]+ \[((propext|Classical\.choice|Quot\.sound)(, )?)*\]$' "$ax")
sorry=$(grep -cE '^SORRY ' "$ax")
pend=$(grep -cE '^PENDIENTE ' "$ax")
if [ "$sorry" -eq 0 ] && ! grep -qE '^ERROR|error:' "$ax" && [ "$total" -gt 0 ]; then
  estado="✅ Todo demostrado (salvo pendientes permitidos)"
else
  estado="❌ Hay sorry no permitidos o errores"
fi
echo "# Erdős #458 y #1203 — estado de las pruebas"
echo
echo "$estado"
echo
echo "| | |"
echo "|---|---|"
echo "| Commit | \`${GITHUB_SHA:-local}\` |"
echo "| Run | ${GITHUB_RUN_ID:-local} |"
echo "| Módulos en \`ErdosLean/\` | $modulos |"
echo "| Jobs de \`lake build\` | ${jobs:-?} |"
echo "| Teoremas revisados | $total |"
echo "| Sólo axiomas estándar (propext, Classical.choice, Quot.sound) | $estandar |"
echo "| Con \`sorry\` (no permitidos) | $sorry |"
echo "| Pendientes (\`sorry\` permitido) | $pend |"
if [ "$pend" -gt 0 ]; then
  echo
  echo "### Pendientes"
  grep -E '^PENDIENTE ' "$ax" | awk '{print "- `" $2 "`"}'
fi
if [ "$sorry" -gt 0 ]; then
  echo
  echo "### Con sorry no permitidos"
  grep -E '^SORRY ' "$ax" | awk '{print "- `" $2 "`"}'
fi
echo
echo "### Informe de axiomas"
echo
echo '```'
cat "$ax"
echo '```'
