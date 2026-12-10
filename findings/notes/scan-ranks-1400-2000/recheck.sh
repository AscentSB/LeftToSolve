# sequential live recheck: prints id with counts of dated notes and release lines
for id in "$@"; do
  t=$(curl -s --max-time 30 "https://lefttosolve.com/p/$id/agent.txt")
  echo "$id len=${#t} notes=$(grep -c -- '--- 20' <<<"$t") rel=$(grep -c ' release: ' <<<"$t") status=$(grep -m1 -o 'Open problem[^·]*\|Solved[^·]*\|already proved[^·]*' <<<"$t")"
  sleep 2
done
