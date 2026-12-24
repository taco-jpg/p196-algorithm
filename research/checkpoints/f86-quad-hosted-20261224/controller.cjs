"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process");
const ROOT="research/checkpoints/f86-full684-quad-graph-20261224";
const BASE="872be24bfca955719056919323a388c1a8a9c492";
const N=130321,PERIOD=684,TABLE=228;
const manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"manifest.json"),"utf8"));
const out=path.join(process.env.RUNNER_TEMP||".","f86-quad-hosted");
const mode=process.argv[2],batch=Number(process.argv[3]||0),limit=32;
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function assert(q,m){if(!q)throw Error(m);}
function readExact(p,digest,bytes){const b=fs.readFileSync(p);assert(sha(b)===digest,"SHA mismatch "+p);if(bytes!==undefined)assert(b.length===bytes,"Length mismatch "+p);return b;}
function atomic(p,b){fs.mkdirSync(path.dirname(p),{recursive:true});const tmp=p+".tmp";const fd=fs.openSync(tmp,"w");try{fs.writeFileSync(fd,b);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}fs.renameSync(tmp,p);}
function writeJSON(p,v){atomic(p,JSON.stringify(v,null,2)+"\n");}
function emit(v){console.log(JSON.stringify(v));}
function codes(a,label){assert(Array.isArray(a),label);for(let i=0;i<a.length;i++)assert(Number.isInteger(a[i])&&a[i]>=0&&a[i]<N&&(i===0||a[i]>a[i-1]),"Unsorted/out-of-bound "+label);}
assert(process.env.GITHUB_RUN_ATTEMPT==="1","Automatic reruns are prohibited; recover the preceding retained outputs first.");
assert(["discover","analyze"].includes(mode),"Unknown mode");
assert(mode!=="discover"||(Number.isInteger(batch)&&batch>=1&&batch<=24),"Invalid discovery batch");
assert(manifest.base_commit===BASE,"Wrong immutable base");
const commit=cp.execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim();
const parents=cp.execFileSync("git",["show","-s","--format=%P","HEAD"],{encoding:"utf8"}).trim();
assert(parents===BASE,"Hosted bootstrap must have exactly the retained base as parent");
assert(process.env.GITHUB_SHA===commit,"Runner checkout mismatch");
readExact(__filename,manifest.controller_sha256);
readExact(".github/workflows/research-f86-quad-hosted.yml",manifest.workflow_sha256);
const rawProgram=readExact(ROOT+"/analyze.js",manifest.program_sha256,10113).toString("utf8");
const input=JSON.parse(readExact(ROOT+"/input.json",manifest.input_sha256,12153));
const seed=JSON.parse(readExact(ROOT+"/PROGRESS.json",manifest.seed_progress_sha256,13081));
readExact(ROOT+"/INDEPENDENT_SOURCE_REVIEW.json",manifest.native_review_sha256,12840);
readExact(ROOT+"/BRIDGE_BINDING.json",manifest.bridge_binding_sha256,1204);
readExact(ROOT+"/physical_bridge/Full684RetainedPrefix.lean.txt",manifest.bridge_sha256,6392);
readExact(ROOT+"/physical_bridge/INDEPENDENT_SOURCE_REVIEW.json",manifest.bridge_review_sha256,4804);
assert(seed.chunks.length===16&&!seed.analysis_complete,"Unexpected seed checkpoint");
assert(seed.program_sha256===manifest.program_sha256&&seed.input_sha256===manifest.input_sha256,"Seed source binding");
const api=Function(rawProgram)(),cache=Array(TABLE),frontiers=Array(PERIOD+1).fill(null);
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
for(let i=0;i<16;i++){
  const m=seed.chunks[i];assert(m.index===i,"Seed index");
  if(i)assert(m.prior_chunk_sha256===previousHash,"Seed hash-chain discontinuity");
  const raw=readExact(ROOT+"/"+m.path,m.sha256,m.bytes);
  const record={index:i,path:m.path,sha256:m.sha256,bytes:m.bytes,storage:"immutable_git_seed",source_commit:i===15?BASE:m.commit};
  ingest(JSON.parse(raw),record);
}
assert(state.actual_row===108&&state.cursor===3211&&state.new_source_states===640000&&state.local_assignments===24320000,"Unexpected restored boundary");
const progressPath=path.join(out,"PROGRESS.json");
let progress=null;
if(fs.existsSync(progressPath)){
  progress=JSON.parse(fs.readFileSync(progressPath,"utf8"));
  assert(progress.base_commit===BASE&&progress.program_sha256===manifest.program_sha256&&progress.input_sha256===manifest.input_sha256,"Hosted source binding");
  assert(progress.commit===commit&&progress.run_id===process.env.GITHUB_RUN_ID&&progress.run_attempt==="1","Different prior run");
  assert(JSON.stringify(progress.chunks.slice(0,16))===JSON.stringify(entries),"Seed ledger changed");
  for(let i=16;i<progress.chunks.length;i++){
    const m=progress.chunks[i];assert(m.index===i&&m.path==="chunks/discovery_"+String(i).padStart(3,"0")+".json","Hosted index/path");
    assert(m.prior_chunk_sha256===previousHash,"Hosted hash-chain discontinuity");
    ingest(JSON.parse(readExact(path.join(out,m.path),m.sha256,m.bytes)),m);
  }
  assert(JSON.stringify(progress.state_after)===JSON.stringify(state),"Saved state disagreement");
}
function checkpoint(status){
  const p={schema:"f86-quad-hosted-progress-v1",status,base_commit:BASE,commit,
    run_id:process.env.GITHUB_RUN_ID,run_attempt:process.env.GITHUB_RUN_ATTEMPT,
    program_sha256:manifest.program_sha256,input_sha256:manifest.input_sha256,
    seed_progress_sha256:manifest.seed_progress_sha256,chunks:entries,state_after:state,
    frontiers_retained:frontiers.filter(x=>x!==null).length,
    local_assignments:state.local_assignments,new_source_states:state.new_source_states,
    runtime_recovery:manifest.runtime_recovery,logical_query_count:1,
    exactly_once_CPU_execution_claimed:false,Lean_compiled:false,P196_resolved:false};
  writeJSON(progressPath,p);return p;
}
fs.mkdirSync(out,{recursive:true});
if(mode==="discover"){
  assert(!fs.existsSync(path.join(out,"ANALYSIS_STARTED.json")),"Analysis already started");
  assert(!state.done,"Discovery is complete; do not execute another discovery batch");
  assert(!fs.existsSync(path.join(out,"batch_"+batch+".json")),"Batch already completed");
  const startRow=state.actual_row,startIndex=entries.length,startCount=state.new_source_states;
  for(let i=0;i<limit&&!state.done;i++){
    const index=entries.length,rel="chunks/discovery_"+String(index).padStart(3,"0")+".json",dest=path.join(out,rel);
    assert(!fs.existsSync(dest),"Unreconciled completed chunk exists; never overwrite or re-enumerate it");
    const t=Date.now(),c=api.advance(input,state,cache),raw=JSON.stringify(c)+"\n";
    const record={index,path:rel,sha256:sha(raw),bytes:Buffer.byteLength(raw),prior_chunk_sha256:previousHash,
      storage:"hosted_artifact",batch,elapsed_ms:Date.now()-t,start:c.start,
      end:{row:c.state_after.actual_row,cursor:c.state_after.cursor},new_source_states:c.new_source_states_delta,
      local_assignments:c.local_assignments_delta,completed_rows:c.completed_rows_delta};
    atomic(dest,raw);
    readExact(dest,record.sha256,record.bytes);
    for(const [row,f]of c.completed_frontiers){assert(frontiers[row]===null,"Duplicate frontier");frontiers[row]=f;}
    state=c.state_after;entries.push(record);previousHash=record.sha256;
    checkpoint(state.done?"DISCOVERY_COMPLETE_ANALYSIS_NOT_STARTED":"DISCOVERY_PARTIAL");
    emit({event:"chunk_saved",index,sha256:record.sha256,bytes:record.bytes,row:state.actual_row,cursor:state.cursor,
      source_states:state.new_source_states,local_assignments:state.local_assignments,done:state.done});
  }
  const summary={batch,start_row:startRow,end_row:state.actual_row,start_index:startIndex,end_index:entries.length-1,
    new_source_states:state.new_source_states-startCount,done:state.done,need_more:!state.done,
    known_frontier_vertices:frontiers.reduce((n,f)=>n+(f?f.length:0),0),memory:process.memoryUsage()};
  writeJSON(path.join(out,"batch_"+batch+".json"),summary);
  if(process.env.GITHUB_OUTPUT)fs.appendFileSync(process.env.GITHUB_OUTPUT,"need_more="+String(!state.done)+"\n");
  emit(summary);
}else{
  assert(state.done&&state.actual_row===PERIOD&&frontiers.every(x=>x!==null),"Discovery incomplete");
  const started=path.join(out,"ANALYSIS_STARTED.json");
  assert(!fs.existsSync(started),"An analysis attempt already exists; inspect it before any retry");
  writeJSON(started,{commit,base_commit:BASE,run_id:process.env.GITHUB_RUN_ID,program_sha256:manifest.program_sha256,
    last_chunk_sha256:previousHash,distinct_sources:state.new_source_states,known_frontier_vertices:frontiers.reduce((n,f)=>n+f.length,0),
    memory:process.memoryUsage(),status:"STARTED_NOT_A_RESULT"});
  checkpoint("ANALYSIS_STARTED_OUTCOME_UNKNOWN");
  try{
    const result=api.analyze(input,state,cache,frontiers);
    const raw=JSON.stringify(result)+"\n";atomic(path.join(out,"result.json"),raw);
    const witnessRaw=JSON.stringify(result.witness)+"\n";atomic(path.join(out,"witness.json"),witnessRaw);
    const receipt={schema:"f86-quad-hosted-result-v1",status:"NATIVE_ANALYSIS_COMPLETE",commit,base_commit:BASE,
      run_id:process.env.GITHUB_RUN_ID,run_attempt:"1",program_sha256:manifest.program_sha256,input_sha256:manifest.input_sha256,
      result_sha256:sha(raw),result_bytes:Buffer.byteLength(raw),witness_sha256:sha(witnessRaw),witness_bytes:Buffer.byteLength(witnessRaw),
      chunks:entries.length,local_assignments:state.local_assignments,distinct_sources:state.new_source_states,
      root_count:result.root_states.length,nonbulk_head_rows:result.nonbulk_head_rows,nonbulk_state_row_count:result.nonbulk_state_rows.length,
      root_states:result.root_states,witness_root:result.witness?.root,witness_anchor_row:result.witness?.anchor_row,
      witness_anchor_state:result.witness?.anchor_state,actual_closure:result.witness?.actual_closure,
      memory:process.memoryUsage(),Lean_compiled:false,physical_cap:false,P196_resolved:false};
    writeJSON(path.join(out,"OUTCOME.json"),receipt);checkpoint("NATIVE_ANALYSIS_COMPLETE");
    emit(receipt);
    console.log("F86_QUAD_WITNESS_JSON "+witnessRaw.trimEnd());
  }catch(e){
    writeJSON(path.join(out,"ANALYSIS_FAILURE.json"),{status:"FAILED_OR_INCOMPLETE_NO_MATHEMATICAL_CONCLUSION",error:String(e),
      commit,run_id:process.env.GITHUB_RUN_ID,Lean_compiled:false,P196_resolved:false});throw e;
  }
}
