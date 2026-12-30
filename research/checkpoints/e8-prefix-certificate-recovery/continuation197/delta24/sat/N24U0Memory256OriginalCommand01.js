async function runOriginalN24U0Memory256() {
  const U=eval(load("RecoveryHashUtilitiesSource")),K="SatN24U0Memory256:";
  if(load(K+"execution_latch"))throw Error("Original attempt already entered");
  const start=load(K+"start_artifact"),command=load(K+"code_artifact");
  if(!start?.full_readback_verified||!command?.full_readback_verified)throw Error("Durable pre-entry records required");
  const coordination=load(K+"central_reservation");
  if(coordination?.status!=="UPDATED_AUTHORIZED")throw Error("Root reservation update required before entry");
  const core=load(K+"patched_core").body;
  const wrapper=load(K+"input:wrapper"),clauses=load("SatN24U0:clauses"),prep=load(K+"preflight");
  if(U.textPin(core).git_blob!=="9ddd00d10d8d3a7a91949a00d85c9930765d4bca"||
    U.textPin(wrapper.body).git_blob!=="a2b6d9be7cccfd4c203eb3e5d6399c429ec78391"||
    prep.dimacs.git_blob!=="5a096a75c5f8b3f03e27a49956bce7e4515a4075"||
    clauses.length!==168725||prep.header.variables!==49020||prep.n!==24||prep.u!==0||prep.laps!==1)throw Error("Frozen input mismatch");
  const record={
    schema:"p196.original-single-even-width-sat-attempt.v1",attempt:"n24-u0-memory256-original01",
    n:24,u:0,laps:1,steps:80,status:"STARTED",started_epoch_ms:Date.now(),
    start_record:start.pin,command:command.pin,core:U.textPin(core),wrapper:wrapper.pin,input:prep.dimacs,
    encoder:prep.encoder,preparation:prep.preparation,reservation:coordination,wall_cap_ms:600000,
    memory_bootstrap_manifest:load(K+"patch_manifest_artifact").pin,
    numerical_controls:load(K+"controls_artifact").pin,
    initialization_attempts:0,successful_initializations:0,ensure_var_calls:0,
    clause_add_calls:0,inconsistent_clause_add_returns:0,solve_calls:0,model_reads:0,
    original_map_calls:0,encoder_calls:0,logs:[],model:null,validation:null,lean_calls:0,theorem_credit:0
  };
  const checkpoint=phase=>{
    record.status=phase;
    store(K+"execution_latch",{
      attempt:record.attempt,status:phase,started_epoch_ms:record.started_epoch_ms,
      solve_started_epoch_ms:record.solve_started_epoch_ms??null,
      initialization_attempts:record.initialization_attempts,successful_initializations:record.successful_initializations,
      clause_add_calls:record.clause_add_calls,solve_calls:record.solve_calls,model_reads:record.model_reads
    });
    store(K+"progress",record);
  };
  checkpoint("INITIALIZATION_ENTERED");
  notify({event:"N24_U0_MEMORY256_ORIGINAL_STARTED",epoch_ms:record.started_epoch_ms,start_record:start.pin});
  try{
    const instantiate=eval("("+wrapper.body.trim()+")");
    record.initialization_attempts=1;
    const solver=instantiate(core,record.logs);
    record.successful_initializations=1;
    record.actual_heap_bytes=solver.M.HEAPU8.buffer.byteLength;
    if(record.actual_heap_bytes!==268435456)throw Error("Configured 256 MiB allocation mismatch");
    solver.M._ensureVar(49020);
    record.ensure_var_calls=1;
    for(const clause of clauses){
      record.clause_add_calls++;
      if(!solver.addClause(clause))record.inconsistent_clause_add_returns++;
    }
    record.load_finished_epoch_ms=Date.now();
    record.solve_started_epoch_ms=Date.now();
    record.solve_calls=1;
    checkpoint("SOLVE_ENTERED");
    notify({event:"N24_U0_MEMORY256_SOLVE_ENTERED",epoch_ms:record.solve_started_epoch_ms,variables:49020,clauses:record.clause_add_calls,wall_cap_ms:600000});
    const sat=solver.solve();
    record.solve_finished_epoch_ms=Date.now();
    record.solve_elapsed_ms=record.solve_finished_epoch_ms-record.solve_started_epoch_ms;
    record.oracle_result=sat?"SAT":"UNSAT";
    if(sat){
      record.model_reads=1;
      record.model=solver.model();
      const model=record.model;
      const shape=model.length===49021&&model[0]===null&&model.slice(1).every(x=>typeof x==="boolean");
      const failedClauses=[];let checked=0;
      for(let j=0;j<clauses.length;j++){
        let satisfied=false;
        for(const lit of clauses[j]){
          if((lit>0&&model[lit]===true)||(lit<0&&model[-lit]===false))satisfied=true;
        }
        checked++;
        if(!satisfied)failedClauses.push(j+1);
      }
      record.validation={model_shape_valid:shape,cnf_clauses_checked:checked,failed_clause_numbers:failedClauses,cnf_valid:shape&&failedClauses.length===0};
      if(record.validation.cnf_valid){
        const half=Array.from({length:12},(_,i)=>{
          let v=0;for(let bit=0;bit<5;bit++)if(model[2+5*i+bit])v+=2**bit;return v;
        });
        const initial=half.concat(half.slice().reverse());
        const sum=half.reduce((a,x)=>a+x,0);
        const filters={
          coefficient_bounds:half.every(x=>Number.isInteger(x)&&x>=0&&x<=18),
          width_24:initial.length===24,
          symmetric:initial.every((x,i)=>x===initial[initial.length-1-i]),
          even_half_sum_mod3_is1:((sum%3)+3)%3===1
        };
        const mapSource=load(K+"input:original_map"),ports=load(K+"ports");
        if(U.textPin(mapSource.body).git_blob!=="3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8")throw Error("Original map identity");
        if(U.textPin(JSON.stringify(ports)+"\n").git_blob!=="f11a3e71e70cce35020e5bf55aada6f1f578d31a")throw Error("Original u0 ports identity");
        const compactMap=eval("(function(){"+mapSource.body+";return compactMap;})()");
        record.original_map_calls=1;
        const mapped=compactMap(initial,ports);
        const exactReturn=mapped.C.length===initial.length&&mapped.C.every((x,i)=>x===initial[i]);
        record.validation={...record.validation,initial_half:half,initial_row:initial,half_sum:sum,
          filters,odd_center_parity_filter:false,alternating_half_mass_filter:false,
          central_singleton:false,original_map_source:mapSource.pin,exact_ports:prep.selected_ports_pin,
          original_map_result:mapped,exact_return:exactReturn,
          computational_positive:Object.values(filters).every(Boolean)&&mapped.ok&&exactReturn,
          restriction_completeness_credit:false};
        record.disposition=record.validation.computational_positive?
          "COMPUTATIONAL_POSITIVE_PENDING_ORIGINAL_LEAN_KERNEL":
          "SAT_MODEL_NOT_A_VALID_ORIGINAL_COMPACT_RETURN";
      }else{
        record.disposition="SAT_MODEL_REJECTED_BY_INDEPENDENT_CNF_CHECK";
      }
    }else{
      record.disposition="ORACLE_UNSAT_RESTRICTED_N24_U0_INSTANCE_ONLY_NO_FORMAL_PROOF";
    }
    record.finished_epoch_ms=Date.now();
    record.total_elapsed_ms=record.finished_epoch_ms-record.started_epoch_ms;
    checkpoint("COMPLETED_"+record.oracle_result);
  }catch(error){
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
