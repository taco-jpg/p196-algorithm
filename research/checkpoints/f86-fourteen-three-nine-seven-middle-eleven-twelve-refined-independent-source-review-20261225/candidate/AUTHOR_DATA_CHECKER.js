"use strict";
const EXPECTED_REFINED_INPUTS = {
  "source": {
    "bytes": 101039,
    "sha256": "c007db0480bf4842fa03e7ef9b2c0c8046dcfc1fed8d96f4888bca1b94a44252",
    "git_blob_sha1": "0e4b8ebc88ca8b6e1b77811272b39f1ef6b88447",
    "mode": "100644"
  },
  "audit": {
    "bytes": 22737,
    "sha256": "a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e",
    "git_blob_sha1": "0e14bddfc53ca898f2fed07233be24464ad82cc6",
    "mode": "100644"
  },
  "parent_source": {
    "bytes": 38796,
    "sha256": "867f148d966fafc7b6ff994626fea1710eb9412b999c77640d3ec0ca1691209d",
    "git_blob_sha1": "7fd86d358416107e00f0108a4edad752d3285594",
    "mode": "100644"
  },
  "parent_audit": {
    "bytes": 20618,
    "sha256": "796f364c02d4d918949b940887131d237ef345b91a8e5b8e9a8263d1860b8b6e",
    "git_blob_sha1": "cb5254ae7a00cd7091de94b0084e2f5243c53467",
    "mode": "100644"
  },
  "private_provider": {
    "bytes": 104128,
    "sha256": "27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57",
    "git_blob_sha1": "30cff57f159a7ac11fee93a88fd0c55ad6f4a69f",
    "mode": "100644"
  },
  "parent_review": {
    "bytes": 65692,
    "sha256": "8ce623397ea86aae53a5cb1e33baa3e6ac1c61c3ada9d9c731d04daf16d74a9e",
    "git_blob_sha1": "1609161f60add5c72a77a26d6a54836763b5bc25",
    "mode": "100644"
  },
  "parent_readback": {
    "bytes": 27581,
    "sha256": "f17b84e97d12dc5f0b0082fa19e736006b2dff0a591f26b45555985c988a5c78",
    "git_blob_sha1": "f1e7f0b177c280f1409a470dbb1c4633ba849e43",
    "mode": "100644"
  },
  "boundary": {
    "bytes": 71178,
    "sha256": "188e16ab60cc8776ea580f4f580b5e8d385d7a45e8f4d63d4e76c6cf6d86c76c",
    "git_blob_sha1": "77c1770cff2e7c35f2ace7a77c78bff8a4dda35f",
    "mode": "100644"
  },
  "copy_ledger": {
    "bytes": 13947,
    "sha256": "05f50f1764fe58989fb6541d261a77d12419f63932ebc8001fb32b29dfe53f2b",
    "git_blob_sha1": "611cbf8c5d470c6508de0230315b6649fc027cdd",
    "mode": "100644"
  },
  "scalar_report": {
    "bytes": 7252,
    "sha256": "943083159c12ff861a37737ef4d5138524dfbaba20b1264560e754cbda453275",
    "git_blob_sha1": "2897c91af784dc6fd5107e4ebdb45a851fd07a14",
    "mode": "100644"
  },
  "tactic_correction": {
    "bytes": 2825,
    "sha256": "f51de71cad81d94e0fe98db40927797d980b38d18703c7da5977ecbbfbe301e7",
    "git_blob_sha1": "a43a005ba2668ec1630d169f39b50e8c5578a9f0",
    "mode": "100644"
  },
  "parent_boundary": {
    "bytes": 90931,
    "sha256": "3bc6240fd71625a35f1e4f0db7550664e5dac58eff605a817ff72b9e695821ee",
    "git_blob_sha1": "14a9c706052ed7df6217c725cba86bdbb7a31d71",
    "mode": "100644"
  },
  "parent_provenance": {
    "bytes": 3126,
    "sha256": "4deeb2f66041b5b5851945aa8f20f946f50b387f9a2c7df79e2c85136c223e8a",
    "git_blob_sha1": "274cc1f101fdec75763ef348bdab0a0495d07af4",
    "mode": "100644"
  },
  "prior_source_graph": {
    "bytes": 23536,
    "sha256": "57b39d201b960592c3554b5e219603353469691ed8459d78d741b07f07712e0a",
    "git_blob_sha1": "7d6789d3ec770535acee799f83a1c976efcf7af9",
    "mode": "100644"
  },
  "fourteen_source": {
    "bytes": 90113,
    "sha256": "8323921dfc9f6650f025d49b689407b0eb98b35dc744ff1f5ea1a24f8c1614f8",
    "git_blob_sha1": "47b83436063984a22d939589dfb992539096ab29",
    "mode": "100644"
  },
  "source_graph": {
    "bytes": 15798,
    "sha256": "8113387a1807b0d1f1f56bbfd02eaed6ed9940b5d08137acdd7042523d8f5da5",
    "git_blob_sha1": "ddf1f761f9d7abc5a327f5f30d0ef510496ca210",
    "mode": "100644"
  }
};

function verifyElevenTwelveRefinedPacket(files,H){
 const checks=[], check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 const ident=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 for(const[k,v]of Object.entries(EXPECTED_REFINED_INPUTS))check("exact input "+k,typeof files[k]==="string"&&ident(H.fingerprint(files[k]),v));
 const b=JSON.parse(files.boundary),p=JSON.parse(files.parent_boundary),pr=JSON.parse(files.parent_review),rb=JSON.parse(files.parent_readback),cl=JSON.parse(files.copy_ledger),sc=JSON.parse(files.scalar_report),tc=JSON.parse(files.tactic_correction),g=JSON.parse(files.source_graph),oldg=JSON.parse(files.prior_source_graph);
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/mg)].flatMap(m=>m[1].trim().split(/\s+/));
 const header=(s,needle)=>{const i=s.indexOf(needle);if(i<0)throw Error("Missing public declaration");const j=s.indexOf(" := by",i);if(j<0)throw Error("Missing proof delimiter");return s.slice(i+needle.length,j);};
 const short=b.endpoint.split(".").at(-1);
 check("complete current source statement",header(files.source,"theorem "+short)===b.complete_source_type);
 check("complete current literal audit",header(files.audit,"example")===b.complete_literal_audit_type);
 check("complete parent source statement",header(files.parent_source,"theorem "+p.endpoint.split(".").at(-1))===b.old_source_type);
 check("complete parent literal audit",header(files.parent_audit,"example")===b.old_literal_audit_type);
 check("source identity",ident(H.fingerprint(files.source),b.source));
 check("audit identity",ident(H.fingerprint(files.audit),b.audit));
 check("parent source identity",ident(H.fingerprint(files.parent_source),b.parent_source_identity));
 check("parent audit identity",ident(H.fingerprint(files.parent_audit),b.parent_audit_identity));
 check("private provider identity",ident(H.fingerprint(files.private_provider),b.private_provider_identity));
 check("one direct source import",eq(imports(files.source),[p.module]));
 check("one direct audit import",eq(imports(files.audit),[b.module]));
 const prefix=s=>s.slice(0,s.indexOf(b.original_prefix_anchor)+b.original_prefix_anchor.length);
 const priorTail=s=>s.slice(s.indexOf(b.original_prefix_anchor)+b.original_prefix_anchor.length).trim();
 check("same original source telescope and five implications",prefix(b.complete_source_type)===prefix(b.old_source_type));
 check("same original literal telescope and five implications",prefix(b.complete_literal_audit_type)===prefix(b.old_literal_audit_type));
 check("same public telescope",b.complete_source_type.startsWith(b.public_telescope+" :")&&b.complete_literal_audit_type.startsWith(b.public_telescope+" :"));
 check("full parent source conclusion retained",b.complete_source_type.includes(priorTail(b.old_source_type)));
 check("full parent literal conclusion retained",b.complete_literal_audit_type.includes(priorTail(b.old_literal_audit_type)));
 check("explicit complete old proof conjunct",files.source.includes("refine ⟨hOld, ?_⟩"));
 check("original 17 binders 14 premises five implications",b.original_binders===17&&b.original_premises===14&&b.leading_conclusion_implications===5);
 check("no additional public premise",b.additional_public_premises===0);
 check("existing branch guards",b.complete_source_type.includes(b.branch_guards)&&b.complete_literal_audit_type.includes(b.branch_guards));
 check("same predecessor statement in both types",b.complete_source_type.includes(b.same_predecessor_statement)&&b.complete_literal_audit_type.includes(b.same_predecessor_statement));
 check("exact five correlated rows",files.source.includes(b.refined_rows_definition));
 check("same derived widths",b.same_predecessor_statement.includes("24 ≤ V")&&b.complete_source_type.includes("26 ≤ L"));
 check("parent genuine candidate",pr.candidate_commit===b.source_parent);
 check("parent genuine complete source statement",pr.complete_source_type===b.old_source_type);
 check("parent genuine complete literal statement",pr.complete_literal_audit_type===b.old_literal_audit_type);
 check("parent genuine source bytes",ident(pr.source,b.parent_source_identity));
 check("parent genuine audit bytes",ident(pr.audit,b.parent_audit_identity));
 check("parent genuine whole readback join",rb.review.commit===b.parent_source_genuine.commit&&rb.candidate.commit===b.source_parent);
 check("source graph current identity",ident(H.fingerprint(files.source_graph),b.source_graph_identity));
 function exactBlock(s,name,bytes){
  const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"(?:\\s|\\()","mg"),m=[...s.matchAll(re)];
  if(m.length!==1)throw Error("Declaration occurrence "+name);
  let n=0,k=m[0].index;
  while(n<bytes&&k<s.length){const cp=s.codePointAt(k);n+=cp<128?1:cp<2048?2:cp<65536?3:4;k+=cp>65535?2:1;}
  if(n!==bytes)throw Error("Declaration byte boundary "+name);
  return s.slice(m[0].index,k);
 }
 check("40 copied private declarations",cl.copies.length===40&&b.private_copy_count===40);
 for(const row of cl.copies){
  const supplier=row.supplier===b.source_parent?files.parent_source:files.private_provider;
  const a=exactBlock(files.source,row.name,row.bytes),z=exactBlock(supplier,row.name,row.bytes);
  check("literal private copy "+row.name,a===z&&ident(H.fingerprint(a),row));
 }
 check("five new private proofs",b.new_private_proofs===5&&b.new_private_names.length===5);
 for(const name of b.new_private_names)check("new private proof "+name,files.source.split("private theorem "+name).length===2);
 check("exact45 private proofs",(files.source.match(/^private theorem /mg)||[]).length===45);
 check("one public theorem",(files.source.match(/^theorem /mg)||[]).length===1);
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no forbidden proof placeholders",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(files.source+"\n"+files.audit)));
 check("no unavailable by_contra tactic",!/\bby_contra\b/.test(clean(files.source)));
 let inverse=files.source;
 check("three exact core-tactic repairs",tc.changes.length===3);
 for(let i=tc.changes.length-1;i>=0;i--){const d=tc.changes[i];check("unique repaired tactic "+i,inverse.split(d.after).length===2);inverse=inverse.replace(d.after,d.before);}
 check("whole tactic inverse",ident(H.fingerprint(inverse),tc.prior_source));
 let forward=inverse;for(const d of tc.changes)forward=forward.replace(d.before,d.after);
 check("whole tactic forward",forward===files.source);
 check("unchanged literal audit across tactic repair",ident(H.fingerprint(files.audit),tc.audit_unchanged));
 check("saved corrected scalar status",sc.status==="PASS_SCALAR_CORRECTION_UNCOMPILED"&&sc.failed===0);
 check("saved87 to82 corrected scalar scope",sc.original_port_count===800&&sc.original_admissible_ports===87&&sc.remaining_ports===82&&sc.excluded_prior_ports.length===5);
 check("saved24 future contradictions",sc.future_forbidden_ports.length===24&&sc.all24_future_ports_contradict&&sc.future_forbidden_ports.every(x=>x.contradiction===true));
 check("saved8 same predecessor ports",sc.predecessor8_ports.length===8&&sc.predecessor8_ports.every(x=>x.pass===true));
 check("no scalar premise or native claim",sc.new_public_premises===0&&sc.Lean===0&&sc.native===0);
 const expectedGraph=JSON.parse(JSON.stringify(oldg.graph));
 for(const a of g.additions){check("new graph import "+a.module,eq(a.imports,imports(files[a.input]))&&ident(a.identity,H.fingerprint(files[a.input])));check("new graph node "+a.module,!Object.hasOwn(expectedGraph,a.module));expectedGraph[a.module]=a.imports;}
 check("whole graph exact composition",eq(expectedGraph,g.graph));
 const entries=Object.entries(g.graph),project=entries.reduce((n,[,es])=>n+es.filter(e=>e.startsWith("P196.")).length,0),standard=entries.reduce((n,[,es])=>n+es.filter(e=>!e.startsWith("P196.")).length,0);
 check("graph66 nodes103 project5 Std",entries.length===66&&project===103&&standard===5);
 check("frozen61 plus4 pending plus target",g.basis.accepted_inputs===61&&g.basis.pending_suppliers===4&&g.basis.target_modules===1);
 check("parent65/102/5 retained",p.accepted_input_count===61&&p.pending_suppliers===3&&p.source_graph_nodes_including_target===65&&p.source_graph_project_edges===102&&p.source_graph_standard_edges===5);
 check("all project imports resolved",entries.every(([,es])=>es.every(e=>!e.startsWith("P196.")||Object.hasOwn(g.graph,e))));
 const active=new Set(),done=new Set();let cycle=false;
 function visit(n){if(active.has(n)){cycle=true;return;}if(done.has(n))return;active.add(n);for(const d of g.graph[n]||[])if(d.startsWith("P196."))visit(d);active.delete(n);done.add(n);}
 for(const[n]of entries)visit(n);check("acyclic whole composed graph",!cycle);
 check("explicit uncompiled boundary",b.compiled===false&&b.native_acceptance===false&&g.native_acceptance===false&&pr.native_acceptance===false);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_CURRENT_REFINED_AUTHOR_DATA":"PASS_CURRENT_REFINED_AUTHOR_DATA_UNCOMPILED",check_count:checks.length,failed,checks,current_inputs:Object.keys(EXPECTED_REFINED_INPUTS).length,scalar_suites_rerun:0,historical_suites_rerun:0,Lean_execution:0,native_acceptance:false,source_identity:b.source,audit_identity:b.audit,graph:{nodes:66,project_edges:103,standard_edges:5},P196:"UNDECIDED"};
}
