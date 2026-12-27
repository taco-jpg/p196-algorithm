function reviewInitialActual(api,texts,utf8,sha256){
 const checks=[]; const ok=(name,condition,detail=null)=>{checks.push({name,pass:!!condition,detail});if(!condition)throw Error("CHECK_FAILED "+name);};
 const pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s))});
 const records=[];
 function extract(s,r){
   const esc=r.name.replace(/[.*+?^$()|[\]\\]/g,"\\$&");
   const re=new RegExp("^(private )?(def|theorem|abbrev|inductive|structure) "+esc+"(?=\\s|\\()","m");
   const m=re.exec(s);ok(r.qualified_name+":unique_declaration",!!m&&s.match(new RegExp(re.source,"gm")).length===1);
   const start=m.index,end0=s.indexOf("\n\n",start),end=end0<0?s.length:end0+1;
   const full=s.slice(start,end);
   let k=full.indexOf(":="),separator=":=";
   if(m[2]==="inductive"||m[2]==="structure"){k=full.indexOf(" where");separator=" where";}
   else {const p=full.indexOf("\n  |");if(p>=0&&(k<0||p<k)){k=p;separator="\n";}}
   ok(r.qualified_name+":complete_separator",k>=0);
   const stack=[];for(const line of s.slice(0,start).split("\n")){
     let q=/^namespace\s+(\S+)\s*$/.exec(line);if(q){stack.push({kind:"namespace",name:q[1]});continue;}
     q=/^section(?:\s+\S+)?\s*$/.exec(line);if(q){stack.push({kind:"section",name:""});continue;}
     if(/^end(?:\s+\S+)?\s*$/.test(line))stack.pop();
   }
   const namespace=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
   return {name:r.name,kind:m[2],namespace,qualified_name:namespace+"."+r.name,start_byte:utf8(s.slice(0,start)).length,end_byte:utf8(s.slice(0,end)).length,full,type:full.slice(0,k),separator,body:full.slice(k+separator.length)};
 }
 ok("own_count",api.own.length===2);ok("called_count",api.called.length===33);ok("source_count",api.source_map.length===12);
 for(const p of api.source_map){const s=texts[p.git_blob];ok("source_exists:"+p.git_blob,typeof s==="string");const q=pin(s);ok("source_bytes:"+p.git_blob,q.bytes===p.bytes);ok("source_sha256:"+p.git_blob,q.sha256===p.sha256);}
 for(const r of [...api.own,...api.called]){
   const s=texts[r.source.git_blob];const actual=extract(s,r);
   for(const f of ["name","kind","namespace","qualified_name","start_byte","end_byte","full","type","separator","body"])ok(r.qualified_name+":"+f,actual[f]===r[f]);
   for(const f of ["full","type","body"]){const q=pin(actual[f]);ok(r.qualified_name+":"+f+"_bytes",q.bytes===r[f+"_pin"].bytes);ok(r.qualified_name+":"+f+"_sha256",q.sha256===r[f+"_pin"].sha256);}
   records.push({qualified_name:r.qualified_name,source:r.source,actual,source_module:r.module});
 }
 const own=api.own,called=api.called,by=n=>called.find(r=>r.name===n),newType=own[1].type,oldType=by("caps_original_selected16_actual_cover").type;
 const expected=oldType.replace("caps_original_selected16_actual_cover","caps_original_selected16_initial_cover").trimEnd()+" ∧\n      InitialCover rows b code.val ";
 ok("exact_original15_type_plus_cover",newType===expected);
 const expectedCases=[[0,2],[0,3],[0,4],[0,5],[1,0],[1,1],[1,4],[1,5],[2,1],[2,2],[2,5],[2,6],[3,1],[3,2],[3,5],[3,6]];
 const actualCases=[...own[0].body.matchAll(/exact caps_initial_reduced_(\d)_(\d) width rows hc b hb hw15 facts/g)].map(m=>[+m[1],+m[2]]);
 ok("exact_sixteen_endpoint_dispatch_order",JSON.stringify(actualCases)===JSON.stringify(expectedCases));
 const domains=[...own[0].body.matchAll(/change code\.val∈(\[[0-9,]+\]) at member/g)].map(m=>JSON.parse(m[1]));
 ok("selected_domains",JSON.stringify(domains)===JSON.stringify([[2,3,4,5],[0,1,4,5],[1,2,5,6],[1,2,5,6]]));
 ok("selected_domain_case0_restricts_existing_future",by("selectedFutureCodeDomain").body.trim()==="if i.val=0 then [2,3,4,5] else futureCodeDomain i");
 ok("future_domain_retains_eight_case0",by("futureCodeDomain").body.includes("if i.val=0 then [0,1,2,3,4,5,6,7]"));
 for(const [i,c] of expectedCases){
   const r=by("caps_initial_reduced_"+i+"_"+c);ok("callee_exists:"+i+"_"+c,!!r);
   ok("same_case_facts:"+i+"_"+c,r.type.replace(/\s+/g,"").includes("(hcase:CaseFactsrowsb("+i+":Fin4))"));
   ok("exact_initial_code:"+i+"_"+c,r.type.trimEnd().endsWith("InitialCover rows b "+c));
 }
 const finalBody="by\n  intro hw15 hV hK hxy\n  obtain ⟨i,code,facts,member,code_eq,correlated⟩ :=\n    caps_original_selected16_actual_cover width rows hc b hb hw12\n      h20 hA hB hC hD h18 hN h21 h36 hw15 hV hK hxy\n  have initial := caps_selected_code_initial_cover\n    width rows hc b hb hw15 i code facts member\n  exact ⟨i,code,facts,member,code_eq,correlated,initial⟩";
 ok("same_witnesses_composition_exact_body",own[1].body.trim()===finalBody);
 const source=texts[api.own[0].source.git_blob];
 ok("two_exact_imports",JSON.stringify([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal22Selected16ActualCover","P196.W20ScalarT240.Terminal22Selected16InitialReduced"]));
 ok("exact_two_axiom_prints",JSON.stringify([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(own.map(r=>r.name)));
 ok("no_unjustified_constructs",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(source.replace(/^#print axioms .*$/gm,"")));
 ok("no_added_arithmetic_enumeration",!/\b(decide|decide_cbv|native_decide)\b/.test(source));
 return {schema:"p196-selected16-initial-actual-root-comparison-v1",status:"SOURCE_API_AND_COMPOSITION_REVIEW_PASS_NATIVE_NOT_INVOKED",checks,records,exact_cases:expectedCases,source_map:api.source_map,actions:{source_invocations:0,finite_proof_evaluations:0,host_probes:0,model_calls:0}};
}
