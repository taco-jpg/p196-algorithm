function bindAcceptedFifth(input, hashText) {
  const need = (ok, message) => { if (!ok) throw new Error(message); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pin = (key, expected) => {
    const got=hashText(input[key]);
    need(got.sha256===expected, key+" bytes changed");
    return got;
  };
  const pins={
    export:pin("export","7a0b8907cd8a9d1fcb198c192c91daa268d4e162339479ec8f83e1a0358a3e55"),
    receipt:pin("receipt","2f33cb7e7e54c3f222a5ff2a982e07c4cbef6b6ef87c06d54fe9713dac86c2a1"),
    graph:pin("graph","28492fc0f6e68892c4f8b94255d0991f98a2b0b5c57891e39c513054b2e10b5b"),
    rank:pin("rank","088b6b28daec9378b8ed3ee2c50cfbfc05234aa92e6b121908f6573ce1dca2fd"),
    planInput:pin("planInput","b342d2b8bbc2c44a77a3144f44a19764f519aa1803d26d0c2376c123d53bfde2"),
    planResult:pin("planResult","b48fac60319fa30437fa674736dfe8d673e96d534adba196133062b2335ed297"),
    graphLean:pin("graphLean","b9c8497335042dba397a9acbf9c8dd8ea891fde830a9d7c4f52fecb6f8f0cb58")
  };
  const receipt=JSON.parse(input.receipt), graph=JSON.parse(input.graph),
    rank=JSON.parse(input.rank), planInput=JSON.parse(input.planInput),
    plan=JSON.parse(input.planResult);
  need(receipt.status==="passed" && receipt.errors.length===0,"Unaccepted receipt");
  need(receipt.source_commit==="234593c4c7680d431285ab55ec7b127e7001437c","Wrong accepted source");
  for(const name of ["build","rules","kernel_replay","axioms"])
    need(receipt.phases[name].status==="passed","Incomplete gate "+name);
  const replay=receipt.phases.kernel_replay, audits=receipt.phases.axioms;
  need(replay.module_count===16 && replay.requested_replay_count===16 &&
    replay.accepted_unchanged_count===0 && replay.incomplete_count===0 &&
    replay.errors.length===0,"Expected sixteen fresh official replays");
  need(Object.keys(replay.accepted_module_keys).length===16,"Missing replay keys");
  need(audits.endpoint_entries_checked===31 && audits.errors.length===0,"Missing endpoint audits");
  const ep=receipt.endpoint_audits.W20ScalarT240FifthDomains;
  const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  need(ep.requested.length===31 && Object.keys(ep.observed_axioms).length===31,"Audit size");
  for(const name of ep.requested) {
    need(Object.prototype.hasOwnProperty.call(ep.observed_axioms,name),"Missing audit "+name);
    need(ep.observed_axioms[name].every(x=>allowed.has(x)),"Unapproved axiom "+name);
  }
  for(const name of ["caps_fifth_domains","caps_fifth_projected_fourth","caps_fifth_projected_pairs"])
    need(ep.requested.includes("W20ScalarT240."+name),"Missing actual-cap endpoint");
  need(receipt.source_modules_sha256["P196.W20ScalarT240.FifthGraph"]===pins.graphLean.sha256,
    "Consumer source not covered by receipt");
  const lines=input.export.trim().split(/\r?\n/);
  need(lines.length===4,"Expected four exact JSON export lines");
  const actual=lines.map(JSON.parse);
  const expected=[graph.stages[graph.stages.length-1],graph.projectedFourth,graph.projectedPairs,
    rank.ranked.map(phase=>phase.map(r=>[r.code,r.entry]))];
  for(let i=0;i<4;i++) need(same(actual[i],expected[i]),"Literal array mismatch "+i);
  const counts=actual.map(phases=>phases.reduce((n,xs)=>n+xs.length,0));
  need(same(counts,[2067,469,120,10659]),"Wrong literal array counts");
  need(actual.every(phases=>phases.length===12),"Wrong clock size");
  need(same(actual[2],planInput.fifthPairs),"Plan pair projection changed");
  need(plan.baseline.fourthClauses===1240 && plan.baseline.retainEveryOriginalClauseBody===true,
    "Existing Fourth bodies must remain");
  need(plan.incrementalClauses===360 && plan.newUnaryClauses===240 &&
    plan.newPairClauses===120 && plan.totalClausesAfterAppend===1600 &&
    plan.newVariables===0 && plan.payloadEmitted===false && plan.activated===false,
    "Plan scope changed");
  let coefficientChecks=0, tupleChecks=0;
  for(let p=0;p<12;p++) {
    need(plan.phases[p].phase===p,"Phase permutation");
    for(const code of actual[0][p]) {
      need(Number.isInteger(code) && code>=0 && code<19**4,"Invalid full code");
      let rest=code;
      for(let j=0;j<4;j++) {
        const digit=rest%19;rest=Math.floor(rest/19);
        need((planInput.fifthMasks[p][j]&(1<<digit))!==0,"Saved mask excludes accepted code");
        need(!plan.phases[p].newUnary[j].includes(digit),"Increment excludes accepted code");
        coefficientChecks++;
      }
      need(rest===0,"Full code overflow");
      need(!plan.phases[p].newPairs.includes(Math.floor(code/361)),"Pair increment excludes accepted code");
      tupleChecks++;
    }
    need(plan.phases[p].newPairs.every(code=>!actual[2][p].includes(code)),
      "New pair blocker is accepted");
  }
  return {
    schema:"p196.fifth-export-plan-binding.v1",
    status:"PASS_ACCEPTED_EXPORT_AND_INACTIVE_PLAN_BINDING",
    source_commit:receipt.source_commit,
    receipt_commit:"6f376b9dd996f56507cf3276f58065e30a66a221",
    accepted_run:51559298106,accepted_job:159352385530,
    plan_commit:"6bd332d24ab0426c56558cf5e538d654d04a7be9",
    pins,exact_array_counts:counts,exact_array_identity:[true,true,true,true],
    accepted_kernel_keys:replay.accepted_module_keys,
    fresh_official_replays:16,standard_axiom_endpoint_audits:31,
    formal_endpoints:["W20ScalarT240.caps_fifth_domains","W20ScalarT240.caps_fifth_projected_fourth",
      "W20ScalarT240.caps_fifth_projected_pairs"],
    formal_scope:"Original capsB width rows=true, width>=5, each independent actual t<240. W23 is width23. Only the clock uses t%12; rows twelve apart are never identified.",
    coefficient_order:["w=X[t][18]","y=X[t][19]","z=X[t][20]","x=X[t][21]"],
    full_code:"w+19*y+361*z+6859*x",pair_code:"z+19*x",
    coefficient_membership_checks:coefficientChecks,accepted_tuple_checks:tupleChecks,
    old_payload:{sha256:"79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef",
      clauses:1240,retain_every_clause_body:true},
    incremental_value_restrictions:{unary:240,by_column:[60,100,80,0],residual_pairs:120,
      clauses:360,total_after_append:1600,new_variables:0},
    activated:false,payload_emitted:false,
    limits:["No graph edge or support union was regenerated.",
      "No solver, propagation, compiler or replay was run by this binder.",
      "This binds existing Lean-backed necessary conditions to a saved value-level plan; it is not a Lean proof of a SAT encoder.",
      "No new literal CNF payload is asserted. A future emitter must reuse actual original model.X and mapping IDs.",
      "The frozen generation3 epoch remains Fourth1240 only."]
  };
}
