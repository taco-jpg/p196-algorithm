async function runOriginalEvenN16U0ThreeLapMemory256() {
  const U=eval(load("RecoveryHashUtilitiesSource"));
  const K="SatEvenN16U0ThreeLapMemory256:";
  const attempt="even-n16-u0-three-lap-memory256-original01";
  if(load(K+"execution_latch"))throw Error("This original attempt already entered; no retry");
  const start=load(K+"start_artifact"),command=load(K+"code_artifact"),grant=load(K+"root_grant");
  if(!start?.full_readback_verified||!command?.full_readback_verified)throw Error("Durable pre-entry records required");
  if(grant?.status!=="AUTHORIZED_ONCE"||grant.attempt!==attempt||
    grant.start_git_blob!==start.pin.git_blob||grant.command_git_blob!==command.pin.git_blob||
    grant.dimacs_git_blob!=="8db06b3fae979410495051a19cfff203098ef1e4"||
    grant.wall_cap_ms!==600000||grant.memory_bytes!==268435456||
    grant.external_watchdog_confirmed!==true||typeof grant.reference!=="string"||!grant.reference.trim())
    throw Error("Exact Root grant and external 600-second watchdog required before entry");
  const fixed={
  "encoder": {
    "git_blob": "142f72f5136450cf9b83c9b158374949b106e5fa",
    "bytes": 3928,
    "sha256": "77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"
  },
  "inverse": {
    "git_blob": "24462135457b61b32aa2117a718adffdaffec0ce",
    "bytes": 14664,
    "sha256": "8b24196cf64ad411cb9f4f83347ed18a19283388b3920067b784df3410a4afeb"
  },
  "dimacs": {
    "git_blob": "8db06b3fae979410495051a19cfff203098ef1e4",
    "bytes": 6338682,
    "sha256": "cf18b1d746e56b26480376822c2350276de1fd455aef1b389433cc9e524f7128"
  },
  "preparation": {
    "git_blob": "79afc6dfabb03e8b1d52993aa8273b68783eccaf",
    "bytes": 55538,
    "sha256": "ac67574dc3ee4975cb3ed3626c9bc45a7cec7eb01ae8b6c40fcdefd1b78b82dd"
  },
  "peer": {
    "git_blob": "536fffb5f18afb1e2d074f1ee2028c67baf2a66c",
    "bytes": 32606,
    "sha256": "9c667bd79d7f6dfa9acae93cc7605a8668fe8af83df128573ac00afb9f3a1063"
  },
  "patched_core": {
    "git_blob": "9ddd00d10d8d3a7a91949a00d85c9930765d4bca",
    "bytes": 237018,
    "sha256": "b15aee2c7658568080646f8307bb1aa6cfaeca5dcfeed42620dbc85ea4717a33"
  },
  "wrapper": {
    "git_blob": "a2b6d9be7cccfd4c203eb3e5d6399c429ec78391",
    "bytes": 740,
    "sha256": "3aeaefab6d0c7b0608272674c955b0b9539be257a22f26015fa354301c2c307d"
  },
  "original_map": {
    "git_blob": "3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8",
    "bytes": 2659,
    "sha256": "6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"
  },
  "core_patch": {
    "git_blob": "6571d549b9453ea2758d89283cb0d28d1ba50868",
    "bytes": 3030,
    "sha256": "8ed45116a3036f24bca161f8e4604fae17ac449860655d49a5d7eb078f118dad"
  },
  "memory_controls": {
    "git_blob": "70241fc8af10bc8082f537eba170c497c577e3d4",
    "bytes": 8054,
    "sha256": "5fab446f2351cbbd1dddf4a673eb39d45f3bc82354c00556a2d10d01d991eb68"
  }
};
  const inputs={};
  for(const role of Object.keys(fixed)){
    const x=load(K+"input:"+role);
    if(!x?.full_readback_verified||typeof x.body!=="string")throw Error("Unrecovered input "+role);
    const got=U.textPin(x.body);
    if(JSON.stringify(U.canon(got))!==JSON.stringify(U.canon(fixed[role])))throw Error("Frozen input mismatch "+role);
    inputs[role]={body:x.body,pin:got};
  }
  if(typeof command.body!=="string"||U.textPin(command.body).git_blob!==command.pin.git_blob||
    typeof start.body!=="string"||U.textPin(start.body).git_blob!==start.pin.git_blob)
    throw Error("Command or start-record body mismatch");
  const startBody=JSON.parse(start.body);
  if(startBody.attempt!==attempt||startBody.command.pin.git_blob!==command.pin.git_blob||
    startBody.input_dimacs.git_blob!==fixed.dimacs.git_blob||startBody.wall_cap_ms!==600000||
    startBody.memory_bytes!==268435456)throw Error("Start-record binding mismatch");
  const prep=JSON.parse(inputs.preparation.body);
  if(prep.selected_call.n!==16||prep.selected_call.u!==0||prep.selected_call.laps!==3||
    prep.generated_instance.variables!==95582||prep.generated_instance.clauses!==331876||
    prep.generated_instance.literal_count!==884619||prep.generated_instance.dimacs.pin.git_blob!==fixed.dimacs.git_blob||
    prep.encoder.pin.git_blob!==fixed.encoder.git_blob)throw Error("Frozen preparation mismatch");
  const ports=prep.original_donor_binding.selected_ports;
  const portPin=U.textPin(JSON.stringify(ports)+"\n");
  if(portPin.git_blob!=="f11a3e71e70cce35020e5bf55aada6f1f578d31a"||
    portPin.bytes!==642||portPin.sha256!=="e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4")
    throw Error("Exact original u0 donor row mismatch");
  const lines=inputs.dimacs.body.split("\n");
  if(lines.pop()!==""||lines.shift()!=="p cnf 95582 331876")throw Error("Exact DIMACS framing mismatch");
  const clauses=[];let literalCount=0,maxVariable=0;
  for(const line of lines){
    const xs=line.split(" ").map(Number);
    if(xs.pop()!==0||xs.length===0)throw Error("Invalid DIMACS clause");
    for(const lit of xs){
      if(!Number.isSafeInteger(lit)||lit===0||Math.abs(lit)>95582)throw Error("Invalid DIMACS literal");
      literalCount++;maxVariable=Math.max(maxVariable,Math.abs(lit));
    }
    clauses.push(xs);
  }
  if(clauses.length!==331876||literalCount!==884619||maxVariable!==95582)throw Error("Parsed input count mismatch");
  const initialHalf=prep.generated_instance.initialHalf,lapHalves=prep.generated_instance.lapHalves;
  if(JSON.stringify(initialHalf)!==JSON.stringify(Array.from({length:8},(_,i)=>Array.from({length:5},(_,j)=>2+5*i+j)))||
    lapHalves.length!==4||lapHalves.some(h=>h.length!==8||h.some(q=>q.length!==5||
      q.some(x=>!Number.isSafeInteger(x)||x===0||Math.abs(x)>95582))))
    throw Error("Frozen model-decoding map mismatch");
  const record={
    schema:"p196.original-single-even-three-lap-sat-attempt.v1",
    attempt,n:16,u:0,laps:3,steps:240,status:"STARTED",started_epoch_ms:Date.now(),
    start_record:start.pin,command:command.pin,input:fixed.dimacs,encoder:fixed.encoder,
    preparation:fixed.preparation,source_peer:fixed.peer,encoder_inverse:fixed.inverse,
    core:fixed.patched_core,wrapper:fixed.wrapper,original_map:fixed.original_map,
    memory_bootstrap_manifest:fixed.core_patch,numerical_controls:fixed.memory_controls,
    reservation:grant,wall_cap_ms:600000,memory_bytes:268435456,
    deadline_scope:"From INITIALIZATION_ENTERED; Root must terminate the functions cell at the deadline if synchronous solve is still running.",
    parsed_input:{variables:95582,clauses:clauses.length,literals:literalCount},
    initialization_attempts:0,successful_initializations:0,ensure_var_calls:0,
    clause_add_calls:0,inconsistent_clause_add_returns:0,solve_calls:0,model_reads:0,
    original_map_calls:0,encoder_calls:0,logs:[],model:null,validation:null,
    lean_calls:0,theorem_credit:0
  };
  record.deadline_epoch_ms=record.started_epoch_ms+600000;
  const checkpoint=phase=>{
    record.status=phase;
    store(K+"execution_latch",{
      attempt,status:phase,started_epoch_ms:record.started_epoch_ms,deadline_epoch_ms:record.deadline_epoch_ms,
      solve_started_epoch_ms:record.solve_started_epoch_ms??null,
      initialization_attempts:record.initialization_attempts,successful_initializations:record.successful_initializations,
      clause_add_calls:record.clause_add_calls,solve_calls:record.solve_calls,model_reads:record.model_reads
    });
    store(K+"progress",record);
  };
  const withinBudget=()=>{if(Date.now()>=record.deadline_epoch_ms)throw Error("ATTEMPT_WALL_CAP_EXCEEDED");};
  checkpoint("INITIALIZATION_ENTERED");
  notify({event:"EVEN_N16_U0_THREE_LAP_MEMORY256_STARTED",epoch_ms:record.started_epoch_ms,
    deadline_epoch_ms:record.deadline_epoch_ms,start_record:start.pin});
  try{
    const instantiate=eval("("+inputs.wrapper.body.trim()+")");
    record.initialization_attempts=1;
    const solver=instantiate(inputs.patched_core.body,record.logs);
    record.successful_initializations=1;
    record.actual_heap_bytes=solver.M.HEAPU8.buffer.byteLength;
    if(record.actual_heap_bytes!==268435456)throw Error("Configured 256 MiB allocation mismatch");
    withinBudget();
    solver.M._ensureVar(95582);record.ensure_var_calls=1;
    for(const clause of clauses){
      record.clause_add_calls++;
      if(!solver.addClause(clause))record.inconsistent_clause_add_returns++;
      if(record.clause_add_calls%4096===0){withinBudget();checkpoint("CLAUSE_LOADING");}
    }
    record.load_finished_epoch_ms=Date.now();withinBudget();
    record.solve_started_epoch_ms=Date.now();record.solve_calls=1;checkpoint("SOLVE_ENTERED");
    notify({event:"EVEN_N16_U0_THREE_LAP_MEMORY256_SOLVE_ENTERED",epoch_ms:record.solve_started_epoch_ms,
      deadline_epoch_ms:record.deadline_epoch_ms,variables:95582,clauses:record.clause_add_calls,wall_cap_ms:600000});
    const sat=solver.solve();
    record.solve_finished_epoch_ms=Date.now();
    record.solve_elapsed_ms=record.solve_finished_epoch_ms-record.solve_started_epoch_ms;
    record.raw_oracle_return=sat?"SAT":"UNSAT";
    withinBudget();
    record.oracle_result=record.raw_oracle_return;
    if(sat){
      record.model_reads=1;record.model=solver.model();
      const model=record.model;
      const shape=model.length===95583&&model[0]===null&&model.slice(1).every(x=>typeof x==="boolean");
      const failedClauses=[];let checked=0;
      for(let j=0;j<clauses.length;j++){
        let satisfied=false;
        for(const lit of clauses[j]){
          if((lit>0&&model[lit]===true)||(lit<0&&model[-lit]===false))satisfied=true;
        }
        checked++;if(!satisfied)failedClauses.push(j+1);
        if(checked%4096===0)withinBudget();
      }
      record.validation={model_shape_valid:shape,cnf_clauses_checked:checked,
        failed_clause_numbers:failedClauses,cnf_valid:shape&&failedClauses.length===0};
      if(record.validation.cnf_valid){
        const truth=lit=>lit>0?model[lit]===true:model[-lit]===false;
        const decodeHalf=h=>h.map(q=>q.reduce((sum,lit,bit)=>sum+(truth(lit)?2**bit:0),0));
        const half=decodeHalf(initialHalf);
        const initial=half.concat(half.slice().reverse());
        const decodedLapRows=lapHalves.map(h=>{const a=decodeHalf(h);return a.concat(a.slice().reverse());});
        const compactMap=eval("(function(){"+inputs.original_map.body+";return compactMap;})()");
        const rows=[initial.slice()],blocks=[];let current=initial;
        for(let lap=0;lap<3;lap++){
          withinBudget();record.original_map_calls++;
          const mapped=compactMap(current,ports);
          blocks.push({lap:lap+1,input_row:current.slice(),result:mapped});
          current=mapped.C;rows.push(current.slice());
        }
        const mod=(x,m)=>((x%m)+m)%m;
        const rowData=rows.map((row,lap)=>{
          const h=row.slice(0,8),mass=h.reduce((a,x)=>a+x,0);
          return {lap,row:row.slice(),half:h,full_half_mass:mass,mass_mod9:mod(mass,9),
            width_16:row.length===16,
            coefficient_bounds:row.every(x=>Number.isInteger(x)&&x>=0&&x<=18),
            symmetric:row.every((x,i)=>x===row[row.length-1-i])};
        });
        const exactReturn=current.length===initial.length&&current.every((x,i)=>x===initial[i]);
        const residues=rowData.map(r=>r.mass_mod9);
        const selectedMassCycle=JSON.stringify(residues)===JSON.stringify([0,6,3,0])||
          JSON.stringify(residues)===JSON.stringify([2,5,8,2]);
        const rowShape=rowData.every(r=>r.width_16&&r.coefficient_bounds&&r.symmetric);
        const compatible=blocks.every(b=>b.result.ok);
        const modelBoundaryMatch=decodedLapRows.every((row,i)=>JSON.stringify(row)===JSON.stringify(rows[i]));
        record.validation={...record.validation,initial_half:half,initial_row:initial,
          original_map_source:fixed.original_map,exact_ports:portPin,
          blocks,rows:rowData,decoded_lap_rows:decodedLapRows,
          decoded_original_lap_boundaries_match:modelBoundaryMatch,
          all_three_blocks_compatible:compatible,mass_residues_mod9:residues,
          selected_mass_cycle:selectedMassCycle,all_rows_shape_valid:rowShape,
          lap_singleton_filter:false,lap_center_parity_filter:false,alternating_filter:false,
          exact_return_after_three_laps:exactReturn,
          computational_positive:rowShape&&compatible&&exactReturn&&selectedMassCycle&&modelBoundaryMatch,
          restriction_completeness_credit:false};
        record.disposition=record.validation.computational_positive?
          "COMPUTATIONAL_POSITIVE_PENDING_ORIGINAL_LEAN_KERNEL":
          "SAT_MODEL_NOT_A_VALID_ORIGINAL_EVEN_THREE_LAP_RETURN";
      }else record.disposition="SAT_MODEL_REJECTED_BY_INDEPENDENT_CNF_CHECK";
    }else record.disposition="ORACLE_UNSAT_RESTRICTED_EVEN_N16_THREE_LAP_INSTANCE_ONLY_NO_FORMAL_PROOF";
    withinBudget();record.finished_epoch_ms=Date.now();
    record.total_elapsed_ms=record.finished_epoch_ms-record.started_epoch_ms;
    checkpoint("COMPLETED_"+record.oracle_result);
  }catch(error){
    record.error={name:error?.name??null,message:String(error),stack:error?.stack??null};
    record.finished_epoch_ms=Date.now();record.total_elapsed_ms=record.finished_epoch_ms-record.started_epoch_ms;
    const timeout=String(error).includes("ATTEMPT_WALL_CAP_EXCEEDED");
    record.disposition=timeout?"UNKNOWN_WALL_CAP_NO_UNSAT_INFERENCE":"UNKNOWN_ERROR_NO_UNSAT_INFERENCE";
    checkpoint(timeout?"UNKNOWN_WALL_CAP":"UNKNOWN_ERROR");
  }
  store(K+"result",record);
  text({attempt:record.attempt,status:record.status,oracle_result:record.oracle_result??null,
    raw_oracle_return:record.raw_oracle_return??null,disposition:record.disposition,
    total_elapsed_ms:record.total_elapsed_ms??null,solve_elapsed_ms:record.solve_elapsed_ms??null,
    actual_heap_bytes:record.actual_heap_bytes??null,
    initialization_attempts:record.initialization_attempts,clause_add_calls:record.clause_add_calls,
    solve_calls:record.solve_calls,model_reads:record.model_reads,original_map_calls:record.original_map_calls,
    logs:record.logs,validation:record.validation,error:record.error??null});
}

