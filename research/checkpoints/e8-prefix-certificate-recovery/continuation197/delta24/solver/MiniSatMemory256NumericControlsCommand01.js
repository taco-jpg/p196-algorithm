function runMemory256NumericControl(name) {
  const U=eval(load("RecoveryHashUtilitiesSource")),K="SatN24U0Memory256:";
  const cases={
    SAT_UNIT:{variables:1,clauses:[[1]],expected:true},
    UNSAT_UNIT:{variables:1,clauses:[[1],[-1]],expected:false},
    SAT_XOR:{variables:2,clauses:[[1,2],[-1,-2]],expected:true},
    UNSAT_FOUR_BINARY:{variables:2,clauses:[[1,2],[1,-2],[-1,2],[-1,-2]],expected:false}
  };
  if(!cases[name])throw Error("Unknown numeric control");
  if(load(K+"control_latch:"+name))throw Error("Control already entered");
  const selected=load(K+"patched_core"),wrapper=load("SatN24U0:input:wrapper");
  if(U.textPin(selected.body).git_blob!=="9ddd00d10d8d3a7a91949a00d85c9930765d4bca"||
     U.textPin(wrapper.body).git_blob!=="a2b6d9be7cccfd4c203eb3e5d6399c429ec78391")throw Error("Control source mismatch");
  const result={name,input:cases[name],source:selected.pin,wrapper:wrapper.pin,
    started_epoch_ms:Date.now(),status:"STARTED",initialization_attempts:0,initializations:0,
    ensure_var_calls:0,clause_add_calls:0,solve_calls:0,model_reads:0,logs:[],model:null};
  store(K+"control_latch:"+name,{status:"STARTED",started_epoch_ms:result.started_epoch_ms});
  try{
    const instantiate=eval("("+wrapper.body.trim()+")");
    result.initialization_attempts=1;
    const solver=instantiate(selected.body,result.logs);
    result.initializations=1;
    result.actual_heap_bytes=solver.M.HEAPU8.buffer.byteLength;
    if(result.actual_heap_bytes!==268435456)throw Error("Configured heap size mismatch");
    solver.M._ensureVar(cases[name].variables);result.ensure_var_calls=1;
    result.clause_returns=[];
    for(const c of cases[name].clauses){result.clause_add_calls++;result.clause_returns.push(solver.addClause(c));}
    result.solve_calls=1;
    result.oracle_result=solver.solve();
    if(result.oracle_result){
      result.model_reads=1;result.model=solver.model();
      result.model_valid=result.model.length===cases[name].variables+1&&
        result.model[0]===null&&result.model.slice(1).every(x=>typeof x==="boolean")&&
        cases[name].clauses.every(c=>c.some(v=>v>0?result.model[v]===true:result.model[-v]===false));
    }else result.model_valid=null;
    result.pass=result.oracle_result===cases[name].expected&&(!result.oracle_result||result.model_valid);
    result.status=result.pass?"PASS":"FAIL";
  }catch(error){
    result.status="UNKNOWN_ERROR";result.pass=false;
    result.error={name:error?.name??null,message:String(error),stack:error?.stack??null};
  }
  result.finished_epoch_ms=Date.now();result.elapsed_ms=result.finished_epoch_ms-result.started_epoch_ms;
  store(K+"control_result:"+name,result);
  store(K+"control_latch:"+name,{status:result.status,finished_epoch_ms:result.finished_epoch_ms});
  text(result);
}
