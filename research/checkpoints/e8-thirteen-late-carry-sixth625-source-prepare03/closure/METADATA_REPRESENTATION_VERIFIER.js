(function Q13Prepare03MetadataRepresentation(input,G){
 const checks=[],ck=(name,c)=>checks.push({name,status:c===true?"PASS":"FAIL"}),observed={};
 for(const rec of input.records){
  const expected=rec.expected,body=rec.body;
  if(rec.kind==="contents"){
   ck("bounded complete Contents array "+rec.path,Array.isArray(body)&&body.length<1000&&body.length===expected.entries.length);
   ck("unique full Contents names "+rec.path,new Set(body.map(x=>x.name)).size===body.length);
   ck("exact candidate Contents ref "+rec.path,rec.url.endsWith("?ref="+input.candidate.commit)&&rec.url.includes("/contents/"+rec.path+"?"));
   const entries=[];
   for(const row of body){const e=expected.entries.find(x=>x.path===row.name);ck("exact returned path "+row.path,!!e&&row.path===rec.path+"/"+row.name);ck("exact returned type and Git identity "+row.path,!!e&&row.type===(e.type==="tree"?"dir":"file")&&row.sha===e.sha);if(!e)continue;if(e.type==="blob")ck("full Contents leaf byte size "+row.path,row.size===e.size);ck("selected modes regular or directory "+row.path,["100644","100755","040000"].includes(e.mode));entries.push({path:row.name,mode:e.mode,type:e.type,sha:row.sha,...(e.type==="blob"?{size:row.size}:{})});}
   ck("exact referenced canonical tree binds every mode "+rec.path,G.treeHash(entries)===expected.sha);
   observed[expected.sha]={sha:expected.sha,tree:entries,truncated:false,representation:"complete Contents array below1000 entries with all modes bound by canonical Git tree hash",source_url:rec.url};
  }else{
   ck("complete Git metadata "+rec.path,body.truncated===false&&body.tree.length===expected.entries.length);
   ck("canonical Git metadata identity "+rec.path,G.treeHash(body.tree)===expected.sha);
   if(rec.kind==="commit_tree_alias")ck("commit alias is exact candidate",body.sha===input.candidate.commit&&rec.url.endsWith("/git/trees/"+input.candidate.commit));
   else ck("direct or retained metadata SHA exact "+rec.path,body.sha===expected.sha);
   observed[expected.sha]={...body,canonical_sha:expected.sha,representation:rec.kind};
  }
 }
 ck("all21 complete subject nodes",input.records.length===21&&Object.keys(observed).length===21);
 const failed=checks.filter(x=>x.status==="FAIL").length;
 return{schema:"p196.e8-thirteen-late-carry-source-prepare03.metadata-representation-checks.v1",status:failed?"FAIL":"PASS",candidate:input.candidate,passed:checks.length-failed,failed,checks,observed,qualification:"Direct tree-SHA404 responses after creation are preserved. Five already-existing complete tree bodies were reused; fifteen new complete Contents arrays and one exact candidate-commit tree alias reconstruct all other nodes. No failed direct read is claimed successful. No tree was recreated.",actions:{tree_recreation:0,opaque_body:0,original:0,ownlog:0,ref:0,runtime:0}};
})
