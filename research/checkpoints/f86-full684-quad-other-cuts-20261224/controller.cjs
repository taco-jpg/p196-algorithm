"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process");
const ROOT="research/checkpoints/f86-full684-quad-other-cuts-20261224";
const BASE="b6ab243e25274d65bd4d47b8d7b835257f785c4c";
const manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"RUNNER.json"),"utf8"));
const cut=Number(process.argv[2]),mode=process.argv[3],batch=Number(process.argv[4]||0);
const N=130321,PERIOD=684,TABLE=228,limit=32;
const out=path.join(process.env.RUNNER_TEMP||".","f86-quad-other-cuts","cut"+cut);
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function assert(q,m){if(!q)throw Error(m);}
function readExact(p,digest,bytes){const b=fs.readFileSync(p);assert(sha(b)===digest,"SHA mismatch "+p);if(bytes!==undefined)assert(b.length===bytes,"Length mismatch "+p);return b;}
function atomic(p,b){fs.mkdirSync(path.dirname(p),{recursive:true});const tmp=p+".tmp",fd=fs.openSync(tmp,"w");try{fs.writeFileSync(fd,b);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}fs.renameSync(tmp,p);}
function writeJSON(p,v){atomic(p,JSON.stringify(v,null,2)+"\n");}
function emit(v){console.log(JSON.stringify(v));}
function codes(a,label){assert(Array.isArray(a),label);for(let i=0;i<a.length;i++)assert(Number.isInteger(a[i])&&a[i]>=0&&a[i]<N&&(i===0||a[i]>a[i-1]),"Unsorted/out-of-bound "+label);}
assert([0,1].includes(cut),"Only the two distinct reserved cuts may run");
assert(["discover","analyze"].includes(mode),"Unknown mode");
assert(process.env.GITHUB_RUN_ATTEMPT==="1","Recover the previous retained output before any run-attempt retry");
assert(mode!=="discover"||(Number.isInteger(batch)&&batch>=1&&batch<=24),"Invalid batch");
const commit=cp.execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim();
assert(cp.execFileSync("git",["show","-s","--format=%P","HEAD"],{encoding:"utf8"}).trim()===BASE,"Wrong immutable source parent");
assert(process.env.GITHUB_SHA===commit&&manifest.base_commit===BASE,"Source checkout mismatch");
readExact(__filename,manifest.controller_sha256);
readExact(".github/workflows/research-f86-quad-other-cuts.yml",manifest.workflow_sha256);
for(const pin of manifest.source_pins)readExact(pin.path,pin.sha256,pin.bytes);
const rawProgram=readExact(ROOT+"/analyze.js",manifest.program_sha256,10780).toString("utf8");
const inputMeta=manifest.inputs[String(cut)];
const input=JSON.parse(readExact(ROOT+"/cut"+cut+"/input.json",inputMeta.sha256,inputMeta.bytes));
assert(input.cut===cut&&input.root_pairs.length===(cut===0?27:62),"Input cut/root binding");
const api=Function(rawProgram)()({cut,root_pairs:input.root_pairs});
const cache=Array(TABLE),frontiers=Array(PERIOD+1).fill(null);
let state=api.initial(input),entries=[],previousHash=null;
function ingest(c,record){
  assert(c.schema==="p196-full684-quad-reachable-chunk-v1","Chunk schema");
  assert(c.start.actual_row===state.actual_row&&c.start.cursor===state.cursor&&c.start.local_assignments===state.local_assignments,"Chunk start discontinuity");
  assert(c.new_source_states_delta===c.transition_delta.length,"Transition count");
  assert(c.local_assignments_delta===38*c.transition_delta.length,"Assignment count");
  const after=c.state_after;
  assert(after.new_source_states===state.new_source_states+c.transition_delta.length,"Cumulative source count");
  assert(after.local_assignments===state.local_assignments+c.local_assignments_delta,"Cumulative assignment count");
  assert(after.actual_row===state.actual_row+c.completed_rows_delta,"Completed row count");
  assert(after.actual_row<=PERIOD&&after.done===(after.actual_row===PERIOD),"Actual row bound");
  assert(c.new_source_states_delta<=40000&&c.completed_rows_delta<=76,"Frozen per-call bounds");
  const expectedRows=c.completed_rows_delta+(after.done?1:0);
  assert(c.completed_frontiers.length===expectedRows,"Retained frontier count");
  for(let j=0;j<c.completed_frontiers.length;j++){
    const [row,f]=c.completed_frontiers[j];
    assert(row===state.actual_row+j&&frontiers[row]===null,"Duplicate or missing actual frontier");
    codes(f,"frontier");
    if(j===0)assert(JSON.stringify(f)===JSON.stringify(state.frontier),"Previous frontier changed");
    frontiers[row]=f;
  }
  for(const [phase,u,edges]of c.transition_delta){
    assert(Number.isInteger(phase)&&phase>=0&&phase<TABLE,"Transition phase");
    assert(Number.isInteger(u)&&u>=0&&u<N,"Transition source");
    const bucket=cache[phase]||(cache[phase]={});
    assert(!Object.hasOwn(bucket,u),"Repeated retained source enumeration");
    let lastTarget=-1;
    for(const q of edges){
      assert(Number.isInteger(q)&&q>=0&&q<38*N,"Packed edge bound");
      const target=Math.floor(q/38);assert(target>lastTarget,"Duplicate or unsorted target");lastTarget=target;
    }
    bucket[u]=edges;
  }
  codes(after.frontier,"current frontier");codes(after.next_frontier,"partial next frontier");
  assert(Number.isInteger(after.cursor)&&after.cursor>=0&&after.cursor<=after.frontier.length,"Cursor bound");
  assert(after.bulk_control_phases.length===new Set(after.bulk_control_phases).size,"Repeated bulk control");
  assert(after.bulk_control_phases.every(x=>Number.isInteger(x)&&x>=0&&x<TABLE),"Bulk phase bound");
  state=after;previousHash=record.sha256;entries.push(record);
}
const progressPath=path.join(out,"PROGRESS.json");
if(fs.existsSync(progressPath)){
  const p=JSON.parse(fs.readFileSync(progressPath,"utf8"));
  assert(p.cut===cut&&p.base_commit===BASE&&p.commit===commit&&p.run_id===process.env.GITHUB_RUN_ID&&p.run_attempt==="1","Prior run mismatch");
  assert(p.program_sha256===manifest.program_sha256&&p.input_sha256===inputMeta.sha256,"Prior source mismatch");
  for(let i=0;i<p.chunks.length;i++){
    const m=p.chunks[i];
    assert(m.index===i&&m.path==="chunks/discovery_"+String(i).padStart(3,"0")+".json","Chunk index/path");
    assert(m.prior_chunk_sha256===previousHash,"Chunk chain discontinuity");
    ingest(JSON.parse(readExact(path.join(out,m.path),m.sha256,m.bytes)),m);
  }
  assert(JSON.stringify(p.state_after)===JSON.stringify(state),"Saved state disagreement");
}
function checkpoint(status){
  const p={schema:"f86-quad-other-cut-progress-v1",status,cut,base_commit:BASE,commit,
    run_id:process.env.GITHUB_RUN_ID,run_attempt:process.env.GITHUB_RUN_ATTEMPT,
    program_sha256:manifest.program_sha256,input_sha256:inputMeta.sha256,
    chunks:entries,state_after:state,frontiers_retained:frontiers.filter(x=>x!==null).length,
    local_assignments:state.local_assignments,new_source_states:state.new_source_states,
    logical_query_count:1,root_count:input.root_pairs.length*361,
    old_pair_triple_width_and_cut2_queries_reexecuted:false,Lean_compiled:false,P196_resolved:false};
  writeJSON(progressPath,p);return p;
}
fs.mkdirSync(out,{recursive:true});
if(mode==="discover"){
  assert(!fs.existsSync(path.join(out,"ANALYSIS_STARTED.json")),"Analysis already started");
  assert(!state.done,"Do not execute discovery after completion");
  assert(!fs.existsSync(path.join(out,"batch_"+batch+".json")),"Batch already completed");
  const first=entries.length,startCount=state.new_source_states;
  for(let k=0;k<limit&&!state.done;k++){
    const index=entries.length,rel="chunks/discovery_"+String(index).padStart(3,"0")+".json",dest=path.join(out,rel);
    assert(!fs.existsSync(dest),"Unindexed completed chunk exists; reconcile without re-enumeration");
    const start=Date.now(),c=api.advance(input,state,cache),raw=JSON.stringify(c)+"\n";
    const m={index,path:rel,sha256:sha(raw),bytes:Buffer.byteLength(raw),prior_chunk_sha256:previousHash,batch,
      elapsed_ms:Date.now()-start,start:c.start,end:{row:c.state_after.actual_row,cursor:c.state_after.cursor},
      new_source_states:c.new_source_states_delta,local_assignments:c.local_assignments_delta,completed_rows:c.completed_rows_delta};
    atomic(dest,raw);readExact(dest,m.sha256,m.bytes);
    for(const [row,f]of c.completed_frontiers){assert(frontiers[row]===null,"Duplicate frontier");frontiers[row]=f;}
    state=c.state_after;entries.push(m);previousHash=m.sha256;
    checkpoint(state.done?"DISCOVERY_COMPLETE_ANALYSIS_NOT_STARTED":"DISCOVERY_PARTIAL");
    emit({event:"chunk_saved",cut,index,sha256:m.sha256,bytes:m.bytes,row:state.actual_row,cursor:state.cursor,
      source_states:state.new_source_states,assignments:state.local_assignments,done:state.done});
  }
  const summary={cut,batch,first_index:first,last_index:entries.length-1,new_sources:state.new_source_states-startCount,
    row:state.actual_row,done:state.done,known_frontier_vertices:frontiers.reduce((n,f)=>n+(f?f.length:0),0),memory:process.memoryUsage()};
  writeJSON(path.join(out,"batch_"+batch+".json"),summary);
  if(process.env.GITHUB_OUTPUT)fs.appendFileSync(process.env.GITHUB_OUTPUT,"need_more="+String(!state.done)+"\n");
  emit(summary);
}else{
  assert(state.done&&state.actual_row===PERIOD&&frontiers.every(f=>f!==null),"Discovery incomplete");
  assert(typeof global.gc==="function","Use --expose-gc for bounded root-label block memory");
  const started=path.join(out,"ANALYSIS_STARTED.json");
  assert(!fs.existsSync(started),"Inspect the recorded analysis attempt before retrying");
  const totalRoots=input.root_pairs.length*361,blocks=[],rootStates=[],badHeads=new Set(),badStates=new Set();
  let processed=0,chosenWitness=null,foundCounterexample=false;
  writeJSON(started,{cut,commit,base_commit:BASE,run_id:process.env.GITHUB_RUN_ID,total_roots:totalRoots,
    max_roots_per_block:1444,last_chunk_sha256:previousHash,status:"STARTED_NOT_A_RESULT"});
  checkpoint("ANALYSIS_STARTED_OUTCOME_UNKNOWN");
  try{
    for(let first=0;first<totalRoots;first+=1444){
      const last=Math.min(totalRoots,first+1444),index=blocks.length,rel="root_blocks/block_"+String(index).padStart(3,"0")+".json";
      assert(first===processed,"Root blocks overlap or leave a gap");
      assert(!fs.existsSync(path.join(out,rel)),"Existing block must be recovered, never rerun blindly");
      let result=api.analyze(input,state,cache,frontiers,first,last);
      assert(result.root_block_start===first&&result.root_block_end===last&&result.initial_root_count===last-first,"Root-block result mismatch");
      const body=JSON.stringify(result)+"\n",m={index,path:rel,sha256:sha(body),bytes:Buffer.byteLength(body),
        first_root:first,last_root:last,root_cycles:result.root_states.length,nonbulk_head_rows:result.nonbulk_head_rows,
        nonbulk_state_rows:result.nonbulk_state_rows};
      atomic(path.join(out,rel),body);readExact(path.join(out,rel),m.sha256,m.bytes);
      blocks.push(m);processed=last;rootStates.push(...result.root_states);
      for(const t of result.nonbulk_head_rows)badHeads.add(t);
      for(const t of result.nonbulk_state_rows)badStates.add(t);
      if(!chosenWitness&&result.witness)chosenWitness=result.witness;
      if(result.nonbulk_head_rows.length){assert(result.witness&&result.witness.actual_closure,"Counterexample witness missing");chosenWitness=result.witness;foundCounterexample=true;}
      const progress={cut,commit,run_id:process.env.GITHUB_RUN_ID,program_sha256:manifest.program_sha256,
        input_sha256:inputMeta.sha256,total_roots:totalRoots,processed_roots:processed,blocks,
        found_counterexample:foundCounterexample,full_census_complete:processed===totalRoots,
        status:"ROOT_BLOCKS_RETAINED_NOT_LEAN_ACCEPTED",Lean_compiled:false,P196_resolved:false};
      writeJSON(path.join(out,"ROOT_BLOCK_PROGRESS.json"),progress);
      emit({event:"root_block_saved",cut,...m,processed_roots:processed,total_roots:totalRoots});
      result=null;global.gc();
      if(foundCounterexample)break;
    }
    assert(foundCounterexample||processed===totalRoots,"Missing root blocks");
    const witnessRaw=JSON.stringify(chosenWitness)+"\n";atomic(path.join(out,"witness.json"),witnessRaw);
    const outcome={schema:"f86-quad-other-cut-native-outcome-v1",
      status:foundCounterexample?"NATIVE_HEAD_FORCING_COUNTEREXAMPLE":"NATIVE_HEAD_FORCING_COMPLETE",
      cut,commit,base_commit:BASE,run_id:process.env.GITHUB_RUN_ID,run_attempt:"1",
      program_sha256:manifest.program_sha256,input_sha256:inputMeta.sha256,
      distinct_sources:state.new_source_states,local_assignments:state.local_assignments,chunks:entries.length,
      total_roots:totalRoots,processed_roots:processed,full_root_census_complete:processed===totalRoots,
      root_blocks:blocks,root_states:rootStates,root_count:rootStates.length,
      nonbulk_head_rows:Array.from(badHeads).sort((a,b)=>a-b),nonbulk_state_rows:Array.from(badStates).sort((a,b)=>a-b),
      all_actual_row_heads_forced_to_bulk:!foundCounterexample&&processed===totalRoots,
      witness_sha256:sha(witnessRaw),witness_bytes:Buffer.byteLength(witnessRaw),
      witness_root:chosenWitness?.root,witness_anchor_row:chosenWitness?.anchor_row,
      old_pair_triple_width_and_cut2_queries_reexecuted:false,transitions_reenumerated_per_root_block:false,
      Lean_compiled:false,physical_cap:false,P196_resolved:false,memory:process.memoryUsage()};
    writeJSON(path.join(out,"OUTCOME.json"),outcome);checkpoint(outcome.status);
    emit(outcome);console.log("F86_OTHER_CUT_WITNESS_JSON "+witnessRaw.trimEnd());
  }catch(e){
    writeJSON(path.join(out,"ANALYSIS_FAILURE.json"),{cut,status:"PARTIAL_OR_UNKNOWN_NO_UNIVERSAL_CONCLUSION",
      error:String(e),completed_root_blocks:blocks,processed_roots:processed,total_roots:totalRoots,
      Lean_compiled:false,P196_resolved:false});throw e;
  }
}
