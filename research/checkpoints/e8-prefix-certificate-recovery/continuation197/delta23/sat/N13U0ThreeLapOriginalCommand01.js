async function runOriginalN13U0ThreeLap() {
  const U = eval(load("RecoveryHashUtilitiesSource"));
  const K = "SatN13U0ThreeLap:";
  if (load(K+"execution_latch")) throw Error("Original attempt already entered");
  const start = load(K+"start_artifact");
  const command = load(K+"code_artifact");
  if (!start?.full_readback_verified || !command?.full_readback_verified) throw Error("Durable pre-entry records required");
  const core = load("PureJSSat:meteor:minisat.js").content;
  const wrapper = load(K+"input:wrapper");
  const clauses = load(K+"clauses");
  const prep = load(K+"preflight");
  if (U.textPin(core).git_blob !== "c97fc2d890a400f336bf295792b0b1ffb115ad75" ||
      U.textPin(wrapper.body).git_blob !== "a2b6d9be7cccfd4c203eb3e5d6399c429ec78391" ||
      prep.dimacs.git_blob !== "e56377755100852c9f47aa7859044eaee49b624c" ||
      clauses.length !== 269564 || prep.header.variables !== 76495 ||
      prep.n !== 13 || prep.u !== 0 || prep.laps !== 3) throw Error("Frozen input mismatch");
  const record = {
    schema: "p196.original-single-three-lap-sat-attempt.v1",
    attempt: "n13-u0-three-lap-original01",
    n: 13, u: 0, laps: 3, steps: 240, status: "STARTED",
    started_epoch_ms: Date.now(),
    start_record: start.pin, command: command.pin,
    core: U.textPin(core), wrapper: wrapper.pin, input: prep.dimacs,
    preparation: prep.preparation, encoder: prep.encoder,
    reservation: prep.reservation, wall_cap_ms: 600000,
    initialization_attempts: 0, successful_initializations: 0,
    ensure_var_calls: 0, clause_add_calls: 0, inconsistent_clause_add_returns: 0,
    solve_calls: 0, model_reads: 0, original_map_calls: 0,
    encoder_calls: 0, logs: [], model: null, validation: null,
    lean_calls: 0, theorem_credit: 0
  };
  const checkpoint = phase => {
    record.status = phase;
    store(K+"execution_latch", {
      attempt: record.attempt, status: phase,
      started_epoch_ms: record.started_epoch_ms,
      solve_started_epoch_ms: record.solve_started_epoch_ms ?? null,
      initialization_attempts: record.initialization_attempts,
      successful_initializations: record.successful_initializations,
      clause_add_calls: record.clause_add_calls,
      solve_calls: record.solve_calls, model_reads: record.model_reads
    });
    store(K+"progress", record);
  };
  checkpoint("INITIALIZATION_ENTERED");
  notify({event:"N13_U0_THREE_LAP_ORIGINAL_STARTED",epoch_ms:record.started_epoch_ms,start_record:start.pin});
  try {
    const instantiate = eval("(" + wrapper.body.trim() + ")");
    record.initialization_attempts = 1;
    const solver = instantiate(core, record.logs);
    record.successful_initializations = 1;
    solver.M._ensureVar(76495);
    record.ensure_var_calls = 1;
    for (const clause of clauses) {
      record.clause_add_calls++;
      if (!solver.addClause(clause)) record.inconsistent_clause_add_returns++;
    }
    record.load_finished_epoch_ms = Date.now();
    record.solve_started_epoch_ms = Date.now();
    record.solve_calls = 1;
    checkpoint("SOLVE_ENTERED");
    notify({event:"N13_U0_THREE_LAP_SOLVE_ENTERED",epoch_ms:record.solve_started_epoch_ms,variables:76495,clauses:record.clause_add_calls,wall_cap_ms:600000});
    const sat = solver.solve();
    record.solve_finished_epoch_ms = Date.now();
    record.solve_elapsed_ms = record.solve_finished_epoch_ms-record.solve_started_epoch_ms;
    record.oracle_result = sat ? "SAT" : "UNSAT";
    if (sat) {
      record.model_reads = 1;
      record.model = solver.model();
      const model = record.model;
      const shape = model.length === 76496 && model[0] === null &&
        model.slice(1).every(x => typeof x === "boolean");
      const failedClauses = [];
      let checked = 0;
      for (let j=0;j<clauses.length;j++) {
        let satisfied = false;
        for (const lit of clauses[j]) {
          if ((lit > 0 && model[lit] === true) || (lit < 0 && model[-lit] === false)) satisfied = true;
        }
        checked++;
        if (!satisfied) failedClauses.push(j+1);
      }
      record.validation = {model_shape_valid:shape,cnf_clauses_checked:checked,failed_clause_numbers:failedClauses,cnf_valid:shape && failedClauses.length===0};
      if (record.validation.cnf_valid) {
        const half = Array.from({length:7},(_,i) => {
          let v=0;for(let bit=0;bit<5;bit++) if(model[2+5*i+bit]) v+=2**bit;return v;
        });
        const initial = half.concat(half.slice(0,6).reverse());
        const mapSource = load(K+"input:original_map");
        if (U.textPin(mapSource.body).git_blob !== "3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8") throw Error("Original map identity");
        const ports = load(K+"ports");
        if(U.textPin(JSON.stringify(ports)+"\n").git_blob !== "f11a3e71e70cce35020e5bf55aada6f1f578d31a") throw Error("Original u0 ports identity");
        const compactMap = eval("(function(){"+mapSource.body+";return compactMap;})()");
        const rows=[initial.slice()], blocks=[];
        let current=initial;
        for(let lap=0;lap<3;lap++){
          record.original_map_calls++;
          const mapped=compactMap(current,ports);
          blocks.push({lap:lap+1,input_row:current.slice(),result:mapped});
          current=mapped.C;
          rows.push(current.slice());
        }
        const mod=(x,m)=>((x%m)+m)%m;
        const rowData=rows.map((row,lap)=>{
          const h=row.slice(0,7);
          const weighted=h.slice(0,6).concat([h[6]/2]);
          const mass=weighted.reduce((a,x)=>a+x,0);
          const alt=weighted.reduce((a,x,i)=>a+(i%2?-x:x),0);
          return {lap,row:row.slice(),half:h,weighted_half:weighted,
            mass,alternating_mass:alt,mass_mod9:mod(mass,9),alternating_mass_mod11:mod(alt,11),
            width_13:row.length===13,
            coefficient_bounds:row.every(x=>Number.isInteger(x)&&x>=0&&x<=18),
            symmetric:row.every((x,i)=>x===row[row.length-1-i]),
            center_even:Number.isInteger(h[6])&&h[6]%2===0};
        });
        const exactReturn=current.length===initial.length&&current.every((x,i)=>x===initial[i]);
        const residues=rowData.map(r=>r.mass_mod9);
        const selectedMassCycle=JSON.stringify(residues)===JSON.stringify([0,6,3,0])||
          JSON.stringify(residues)===JSON.stringify([2,5,8,2]);
        const selectedAlt=rowData.slice(0,3).every(r=>r.alternating_mass_mod11===2);
        const rowShape=rowData.every(r=>r.width_13&&r.coefficient_bounds&&r.symmetric&&r.center_even);
        const compatible=blocks.every(b=>b.result.ok);
        record.validation={...record.validation,initial_half:half,initial_row:initial,
          original_map_source:mapSource.pin,exact_ports:prep.selected_ports_pin,
          blocks,rows:rowData,all_three_blocks_compatible:compatible,
          mass_residues_mod9:residues,selected_mass_cycle:selectedMassCycle,
          selected_alternating_residue_each_lap:selectedAlt,all_rows_shape_valid:rowShape,
          exact_return_after_three_laps:exactReturn,
          computational_positive:rowShape&&compatible&&exactReturn&&selectedMassCycle&&selectedAlt,
          restriction_completeness_credit:false};
        record.disposition=record.validation.computational_positive?
          "COMPUTATIONAL_POSITIVE_PENDING_ORIGINAL_LEAN_KERNEL":
          "SAT_MODEL_NOT_A_VALID_ORIGINAL_THREE_LAP_RETURN";
      } else {
        record.disposition="SAT_MODEL_REJECTED_BY_INDEPENDENT_CNF_CHECK";
      }
    } else {
      record.disposition="ORACLE_UNSAT_RESTRICTED_THREE_LAP_INSTANCE_ONLY_NO_FORMAL_PROOF";
    }
    record.finished_epoch_ms=Date.now();
    record.total_elapsed_ms=record.finished_epoch_ms-record.started_epoch_ms;
    checkpoint("COMPLETED_"+record.oracle_result);
  } catch(error) {
    record.error={name:error?.name??null,message:String(error),stack:error?.stack??null};
    record.finished_epoch_ms=Date.now();
    record.total_elapsed_ms=record.finished_epoch_ms-record.started_epoch_ms;
    record.disposition="UNKNOWN_ERROR_NO_UNSAT_INFERENCE";
    checkpoint("UNKNOWN_ERROR");
  }
  store(K+"result",record);
  text({attempt:record.attempt,status:record.status,oracle_result:record.oracle_result??null,
    disposition:record.disposition,solve_elapsed_ms:record.solve_elapsed_ms??null,
    initialization_attempts:record.initialization_attempts,clause_add_calls:record.clause_add_calls,
    solve_calls:record.solve_calls,model_reads:record.model_reads,original_map_calls:record.original_map_calls,
    logs:record.logs,validation:record.validation,error:record.error??null});
}
