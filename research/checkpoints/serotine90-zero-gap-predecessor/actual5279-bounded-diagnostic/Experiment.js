function runActual5279Experiment(input) {
  if (input.seed !== "196" || input.minimum_target_time !== 92 || input.maximum_transitions !== 2500)
    throw Error("Only the declared bounded experiment is permitted");
  const step = s => (BigInt(s) + BigInt([...s].reverse().join(""))).toString();
  function row(s) {
    const digits = [...s].reverse().map(Number), width = digits.length;
    const pairs = digits.map((d,i) => d + digits[width-1-i]);
    const carries = [0], outputDigits = [];
    for (let i=0;i<width;i++) {
      const total = pairs[i] + carries[i];
      outputDigits.push(total % 10);
      carries.push(Math.floor(total / 10));
    }
    if (carries[width]) outputDigits.push(carries[width]);
    const recurrenceStep = outputDigits.reverse().join("").replace(/^0+(?=.)/,"");
    if (recurrenceStep !== step(s)) throw Error("Independent decimal recurrence mismatch");
    return {value:s,width,digits_lsf:digits,paired_columns:pairs,carries,next_value:recurrenceStep};
  }
  const orbit = ["196"];
  let targetPrefixCandidates = 0, sameWidthCandidates = 0, columnTwoCandidates = 0;
  let match = null, transitions = 0;
  for (let current=0; current<input.maximum_transitions; current++) {
    orbit.push(step(orbit[current])); transitions++;
    if (current < input.minimum_target_time) continue;
    const d = row(orbit[current]);
    if (![5,2,7,9].every((x,i)=>d.paired_columns[i]===x)) continue;
    targetPrefixCandidates++;
    const r = row(orbit[current+1]), W=d.width;
    if (r.width !== W) continue;
    sameWidthCandidates++;
    if (r.paired_columns[2] !== 15) continue;
    columnTwoCandidates++;
    if (r.carries[W-3] !== 1) continue;
    const v = row(orbit[current-3]), q=row(orbit[current-2]), p=row(orbit[current-1]), V=v.width;
    const first = v.paired_columns.findIndex((x,i)=>i>=5 && x!==9);
    if (first < 0) throw Error("A matching row lacked a physical oldest departure");
    const corridor = [];
    for(let j=5;j<first;j++) corridor.push({
      index:j, v:v.paired_columns[j], q:q.paired_columns[j], p:p.paired_columns[j], d:d.paired_columns[j],
      v_low:v.carries[j],v_high:v.carries[V-j],q_low:q.carries[j],q_high:q.carries[W-j],
      p_low:p.carries[j],p_high:p.carries[W-j]
    });
    const departure = {
      index:first,v:v.paired_columns[first],q:q.paired_columns[first],p:p.paired_columns[first],
      d:d.paired_columns[first],r:r.paired_columns[first],
      alpha:q.carries[W-(first+1)],beta:p.carries[W-(first+1)],gamma:v.carries[V-(first+1)],
      v_low:v.carries[first],v_high:v.carries[V-first],q_low:q.carries[first],q_high:q.carries[W-first],
      p_low:p.carries[first],p_high:p.carries[W-first]
    };
    const following = {index:first+1,v:v.paired_columns[first+1],q:q.paired_columns[first+1],
      p:p.paired_columns[first+1],d:d.paired_columns[first+1],r:r.paired_columns[first+1],
      v_low:v.carries[first+1],v_high:v.carries[V-(first+1)],
      q_low:q.carries[first+1],q_high:q.carries[W-(first+1)],
      p_low:p.carries[first+1],p_high:p.carries[W-(first+1)]};
    const silent14 = departure.v===14 && departure.d===9 && following.d===9;
    let mirror = null;
    if(silent14 && following.v===9) {
      const start=first+2, exit=v.paired_columns.findIndex((x,j)=>j>=start && x!==9);
      if(exit<0) throw Error("Mirror branch lacked a finite departure");
      const columns=[];
      for(let j=start;j<=exit;j++) columns.push({
        index:j,v:v.paired_columns[j],q:q.paired_columns[j],p:p.paired_columns[j],
        d:d.paired_columns[j],r:r.paired_columns[j],
        v_low:v.carries[j],v_high:v.carries[V-j],q_low:q.carries[j],q_high:q.carries[W-j],
        p_low:p.carries[j],p_high:p.carries[W-j],
        alpha:q.carries[W-(j+1)],beta:p.carries[W-(j+1)],gamma:v.carries[V-(j+1)]
      });
      mirror={start,exit,columns};
    }
    match={target_time:current,source35_time_if_relabelled:current+18,rows:{v,q,p,d,r},
      row_times:{v:current-3,q:current-2,p:current-1,d:current,r:current+1},
      clocks:{v:v.carries[V],q:q.carries[q.width],p:p.carries[p.width],d:d.carries[W],r:r.carries[W]},
      same_joins:[v.next_value===q.value,q.next_value===p.value,p.next_value===d.value,d.next_value===r.value],
      initial_nine_corridor:corridor,first_departure:departure,following_column:following,silent14,mirror};
    break;
  }
  return {schema:"p196-bounded-actual5279-local-forward-experiment-v1",inputs:input,
    transitions_executed:transitions,target_times_examined:[input.minimum_target_time,transitions-1],
    target_prefix_candidates:targetPrefixCandidates,same_width_candidates:sameWidthCandidates,
    column_two_candidates:columnTwoCandidates,match_found:match!==null,match,
    all_visited_rows_nonpalindromic:orbit.every(s=>s!==[...s].reverse().join("")),
    exact_orbit_values:orbit,
    qualification:"Exact BigInt decimal computation; not Lean execution, not a global exclusion or a future-palindrome witness."};
}
