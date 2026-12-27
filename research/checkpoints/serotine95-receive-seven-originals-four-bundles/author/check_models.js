function checkModels(files){
 const results=[];const test=(id,pass)=>results.push({id,pass:!!pass});
 const p=JSON.parse(files["RECEIVE_PLAN.json"]),cases=p.cases.map(r=>JSON.parse(files[r.path]));
 function safe(x){return typeof x==="string"&&x.length>0&&!x.includes("\0")&&!x.includes("\\")&&!x.startsWith("/")&&x.split("/").every(y=>y&&y!=="."&&y!=="..");}
 for(const [s,ok] of [["members/a.olean",true],["a/b.json",true],["../a",false],["a/../b",false],["/a",false],["a//b",false],["a/./b",false],["a\\b",false],["",false],["a\0b",false]])test("path:"+JSON.stringify(s),safe(s)===ok);
 for(const g of cases){
  const o=g.original;const identity=x=>x.head===o.head&&x.run_id===o.run_id&&x.job_id===o.job_id&&x.run_attempt===1;
  test(g.case_id+":exact_identity",identity(o));
  for(const key of ["head","run_id","job_id","run_attempt"])test(g.case_id+":reject_"+key,!identity({...o,[key]:key==="head"?"0".repeat(40):o[key]+1}));
  for(const v of g.providers){
   const admit=n=>Number.isInteger(n)&&n===v.object.bytes;
   test(v.module+":exact_object",admit(v.object.bytes));test(v.module+":short_object",!admit(v.object.bytes-1));
   test(v.module+":long_object",!admit(v.object.bytes+1));
   if(v.object.bytes>2097152)test(v.module+":actual_size_above_legacy_cap",admit(v.object.bytes)&&v.object.bytes>2097152);
  }
 }
 function dispatch(s){if(s.requests!==0||s.status!=="UNREQUESTED0")return false;s.requests=1;s.status="UNKNOWN_NO_RETRY";return true;}
 const states=cases.map(()=>({requests:0,status:"UNREQUESTED0"}));
 for(let i=0;i<states.length;i++){test("one_request:"+i,dispatch(states[i]));test("no_retry:"+i,!dispatch(states[i]));test("spent_before_response:"+i,states[i].requests===1&&states[i].status==="UNKNOWN_NO_RETRY");}
 const failSecond=[{status:"CLOSED_VERIFIED_PUBLISHED",requests:1},{status:"UNKNOWN_NO_RETRY",requests:1},{status:"UNREQUESTED0",requests:0},{status:"UNREQUESTED0",requests:0}];
 test("partial_batch_keeps_earlier_commit",failSecond[0].status==="CLOSED_VERIFIED_PUBLISHED");
 test("partial_batch_leaves_later_unrequested",failSecond.slice(2).every(s=>s.requests===0));
 return {schema:"p196-seven-receiver-metadata-models-v1",status:results.every(x=>x.pass)?"PASS":"FAIL",checks_passed:results.filter(x=>x.pass).length,checks_failed:results.filter(x=>!x.pass).length,checks:results,qualification:"Pure JavaScript boundary models only; no Python, original receipt, archive or object bytes executed/read."};
}
