async function runOriginalN15U0() {
  const U = eval(load("RecoveryHashUtilitiesSource"));
  if (load("SatN15U0:execution_latch")) throw Error("Original attempt already entered");
  const start = load("SatN15U0:start_artifact");
  const command = load("SatN15U0:code_artifact");
  if (!start?.full_readback_verified || !command?.full_readback_verified) throw Error("Durable pre-entry records required");
  const core = load("PureJSSat:meteor:minisat.js").content;
  const wrapper = load("SatN15U0:input:wrapper");
  const clauses = load("SatN15U0:clauses");
  const prep = load("SatN15U0:preflight");
  if (U.textPin(core).git_blob !== "c97fc2d890a400f336bf295792b0b1ffb115ad75" ||
      U.textPin(wrapper.body).git_blob !== "a2b6d9be7cccfd4c203eb3e5d6399c429ec78391" ||
      prep.dimacs.git_blob !== "340268d7877cccc7b7b5be29e4df24c0f9117898" ||
      clauses.length !== 104116 || prep.header.variables !== 29795) throw Error("Frozen input mismatch");
  const record = {
    schema: "p196.original-single-sat-attempt.v1",
    attempt: "n15-u0-filtered-original01",
    n: 15, u: 0, status: "STARTED",
    started_epoch_ms: Date.now(),
    start_record: start.pin, command: command.pin,
    core: U.textPin(core), wrapper: wrapper.pin, input: prep.dimacs,
    initialization_attempts: 0, successful_initializations: 0,
    ensure_var_calls: 0, clause_add_calls: 0, inconsistent_clause_add_returns: 0,
    solve_calls: 0, model_reads: 0, original_map_calls: 0,
    logs: [], model: null, validation: null,
    lean_calls: 0, theorem_credit: 0
  };
  const checkpoint = phase => {
    record.status = phase;
    store("SatN15U0:execution_latch", {
      attempt: record.attempt, status: phase,
      started_epoch_ms: record.started_epoch_ms,
      solve_started_epoch_ms: record.solve_started_epoch_ms ?? null,
      initialization_attempts: record.initialization_attempts,
      successful_initializations: record.successful_initializations,
      clause_add_calls: record.clause_add_calls,
      solve_calls: record.solve_calls, model_reads: record.model_reads
    });
    store("SatN15U0:progress", record);
  };
  checkpoint("INITIALIZATION_ENTERED");
  notify({event:"N15_U0_ORIGINAL_ATTEMPT_STARTED",epoch_ms:record.started_epoch_ms,start_record:start.pin});
  try {
    const instantiate = eval("(" + wrapper.body.trim() + ")");
    record.initialization_attempts = 1;
    const solver = instantiate(core, record.logs);
    record.successful_initializations = 1;
    solver.M._ensureVar(29795);
    record.ensure_var_calls = 1;
    for (const clause of clauses) {
      record.clause_add_calls++;
      if (!solver.addClause(clause)) record.inconsistent_clause_add_returns++;
    }
    record.load_finished_epoch_ms = Date.now();
    record.solve_started_epoch_ms = Date.now();
    record.solve_calls = 1;
    checkpoint("SOLVE_ENTERED");
    notify({event:"N15_U0_SOLVE_ENTERED",epoch_ms:record.solve_started_epoch_ms,variables:29795,clauses:record.clause_add_calls,wall_cap_ms:300000});
    const sat = solver.solve();
    record.solve_finished_epoch_ms = Date.now();
    record.solve_elapsed_ms = record.solve_finished_epoch_ms - record.solve_started_epoch_ms;
    record.oracle_result = sat ? "SAT" : "UNSAT";
    if (sat) {
      record.model_reads = 1;
      record.model = solver.model();
      const model = record.model;
      const shape = model.length === 29796 && model[0] === null &&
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
        const half = Array.from({length:8},(_,i) => {
          let v=0;for(let bit=0;bit<5;bit++) if(model[2+5*i+bit]) v+=2**bit;return v;
        });
        const initial = half.concat(half.slice(0,7).reverse());
        const normalizedMod = (x,m) => ((x%m)+m)%m;
        const weightedHalf = half.slice(0,7).concat([half[7]/2]);
        const mass = weightedHalf.reduce((a,x)=>a+x,0);
        const alternatingMass = weightedHalf.reduce((a,x,i)=>a+(i%2?-x:x),0);
        const filters = {
          coefficient_bounds:half.every(x=>Number.isInteger(x)&&x>=0&&x<=18),
          width_15:initial.length===15,
          symmetric:initial.every((x,i)=>x===initial[initial.length-1-i]),
          center_even:half[7]%2===0,
          half_mass_mod3_is1:normalizedMod(mass,3)===1,
          alternating_half_mass_mod11_is2:normalizedMod(alternatingMass,11)===2
        };
        const mapSource = load("SatN15U0:input:original_map");
        if(U.textPin(mapSource.body).git_blob!=="3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8") throw Error("Original map identity");
        const compactMap = eval("(function(){"+mapSource.body+";return compactMap;})()");
        record.original_map_calls = 1;
        const mapped = compactMap(initial, load("SatN15U0:ports"));
        const exactReturn = mapped.C.length===initial.length && mapped.C.every((x,i)=>x===initial[i]);
        record.validation = {...record.validation,initial_half:half,initial_row:initial,filters,
          half_mass:mass,alternating_half_mass:alternatingMass,
          original_map_source:mapSource.pin,original_map_result:mapped,exact_return:exactReturn,
          computational_positive: Object.values(filters).every(Boolean) && mapped.ok && exactReturn,
          restriction_completeness_credit:false};
        record.disposition = record.validation.computational_positive ?
          "COMPUTATIONAL_POSITIVE_PENDING_ORIGINAL_LEAN_KERNEL" :
          "SAT_MODEL_NOT_A_VALID_ORIGINAL_RETURN";
      } else {
        record.disposition = "SAT_MODEL_REJECTED_BY_INDEPENDENT_CNF_CHECK";
      }
    } else {
      record.disposition = "ORACLE_UNSAT_RESTRICTED_INSTANCE_ONLY_NO_FORMAL_PROOF";
    }
    record.finished_epoch_ms = Date.now();
    record.total_elapsed_ms = record.finished_epoch_ms-record.started_epoch_ms;
    checkpoint("COMPLETED_"+record.oracle_result);
  } catch (error) {
    record.error = {name:error?.name??null,message:String(error),stack:error?.stack??null};
    record.finished_epoch_ms = Date.now();
    record.total_elapsed_ms = record.finished_epoch_ms-record.started_epoch_ms;
    record.disposition = "UNKNOWN_ERROR_NO_UNSAT_INFERENCE";
    checkpoint("UNKNOWN_ERROR");
  }
  store("SatN15U0:result",record);
  text({attempt:record.attempt,status:record.status,oracle_result:record.oracle_result??null,
    disposition:record.disposition,solve_elapsed_ms:record.solve_elapsed_ms??null,
    initialization_attempts:record.initialization_attempts,clause_add_calls:record.clause_add_calls,
    solve_calls:record.solve_calls,model_reads:record.model_reads,logs:record.logs,
    validation:record.validation,error:record.error??null});
}
