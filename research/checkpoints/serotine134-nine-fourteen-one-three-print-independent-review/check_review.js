function checkReview(I,B,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),count=(s,t)=>s.split(t).length-1;
 function pin(id,s,p){const q=H(s);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const x=d.lastIndexOf("\n/--");if(x>=0)d=d.slice(0,x);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Explicit binder");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
 function examples(s){return [...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let d=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);d=d.split("\n#print ")[0];const p=d.indexOf(":= by");return {type:d.slice(7,p),call:d.slice(p+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}

 for(const [k,r]of Object.entries(I.references)){check("reference/"+k+"/ordinary-path",!/(?:ORIGINAL_LOG|\.olean$|\.trace$|\.zip$|\.tar$|terminal)/i.test(r.path));check("reference/"+k+"/full-origin",/^[0-9a-f]{40}$/.test(r.commit));pin("reference/"+k,B[k],r);}
 for(const [k,m]of Object.entries(I.actual_metadata))pin("metadata/"+k,m.body,m.pin);
 const A=JSON.parse(B.api),D=JSON.parse(B.adapter),P=JSON.parse(B.prior_report),Q=JSON.parse(B.prior_receipt),S=JSON.parse(B.status);
 const sourceNames=[...B.source.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(m=>m[1]),oldNames=[...B.baseline_source.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(m=>m[1]);
 check("source/exact-current-origin",I.source_commit==="ccea1989e0ad01772e61beb0aaf34f5e4d58aab5");
 check("audit/original-origin",I.audit_commit==="1f3dfb70135fce9970965d9b5605928cfbe9f95b"&&I.references.audit.commit===I.audit_commit);
 check("adapter/forward-whole",B.source===B.baseline_source+D.literal_suffix);
 check("adapter/inverse-whole",B.source.endsWith(D.literal_suffix)&&B.source.slice(0,-D.literal_suffix.length)===B.baseline_source);
 check("adapter/one-suffix",count(B.source,D.literal_suffix)===1);
 pin("adapter/base-source",B.baseline_source,D.base_source);
 pin("adapter/current-source",B.source,D.current_source);
 pin("adapter/audit",B.audit,D.audit);
 pin("adapter/suffix",D.literal_suffix,D.suffix_pin);
 check("adapter/suffix-710-bytes",H(D.literal_suffix).bytes===710);
 check("adapter/current-source-path",D.current_source.path===I.references.source.path);
 check("adapter/base-origin",D.base_source.commit===I.references.baseline_source.commit&&D.base_source.path===I.references.baseline_source.path);
 check("adapter/original-audit-authority",D.audit.commit===I.references.audit.commit&&D.audit.path===I.references.audit.path);
 check("declarations/whole-name-list",eq(sourceNames,oldNames)&&sourceNames.length===39);
 for(const n of sourceNames)check("declaration/literal/"+n,decl(B.source,n)===decl(B.baseline_source,n));
 check("imports/literal",eq(B.source.match(/^import .+$/gm),B.baseline_source.match(/^import .+$/gm)));
 check("options/literal",eq(B.source.match(/^set_option .+$/gm),B.baseline_source.match(/^set_option .+$/gm)));
 check("api/literal-complete-file",B.api===B.baseline_api);
 check("api/module",A.module===I.module);
 check("api/count",A.endpoints.length===6&&A.full_type_count===6&&A.explicit_imported_types===6);
 const ex=examples(B.audit),bytes=[202,217,218,218,218,286],callers=[8,9,9,9,9,13];
 check("audit/six-complete-examples",ex.length===6);
 for(let i=0;i<A.endpoints.length;i++){
  const ep=A.endpoints[i],n=ep.split(".").at(-1),t=raw(B.source,n),a=ex[i].type,o=args(t);
  check("api/"+n+"/raw-public",A.raw_public_types[ep]===t);
  check("api/"+n+"/raw-audit",A.raw_expanded_types[ep]===a);
  check("api/"+n+"/trim-public",A.full_public_types[ep]===t.trim());
  check("api/"+n+"/trim-audit",A.full_expanded_types[ep]===a.trim());
  check("api/"+n+"/literal-equality",t===a);
  check("api/"+n+"/raw-bytes",H(t).bytes===bytes[i]);
  check("api/"+n+"/argument-order",eq(A.argument_order[ep],o)&&o.length===callers[i]);
  check("api/"+n+"/explicit-count",A.explicit_argument_counts[ep]===callers[i]);
  check("api/"+n+"/complete-audit-call",eq(ex[i].call,[ep,...o]));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("inherited/"+n+"/"+k,A[k][ep]===P[k][ep]);
 }
 const cmds=A.endpoints.map(x=>"#print axioms "+x);
 check("prints/source-six-exact",eq(B.source.match(/^#print axioms .+$/gm),cmds));
 check("prints/audit-six-exact",eq(B.audit.match(/^#print axioms .+$/gm),cmds));
 check("prints/suffix-only-commands",D.literal_suffix==="\n"+cmds.join("\n")+"\n");
 check("prints/descriptor-endpoints",eq(D.source_axiom_resolved_endpoints,A.endpoints));
 check("prior/current-report-identity",D.prior_whole_genuine.report===I.references.prior_report.commit&&D.prior_whole_genuine.final===I.references.prior_receipt.commit);
 check("prior/standard-pass",P.schema==="p196-independent-source-api-review-v1"&&P.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("prior/exact-source-audit",P.source.commit===I.references.baseline_source.commit&&P.audit.commit===I.references.audit.commit&&P.source.git_blob===H(B.baseline_source).git_blob&&P.audit.git_blob===H(B.audit).git_blob);
 check("prior/513-independent-attributed",P.checks_passed===513&&P.checks_failed===0);
 check("prior/eighteen-findings",P.findings_count===18&&P.findings.length===18);
 check("prior/receipt-binds-report",Q.report_commit===I.references.prior_report.commit&&Q.report.git_blob===H(B.prior_report).git_blob);
 check("prior/source-only",P.native_acceptance===false&&P.kernel_verified===false);
 check("status/source-only",S.status==="SOURCE_ONLY_NATIVE_PENDING"&&S.native_acceptance===false);
 pin("status/source",B.source,S.source);pin("status/audit",B.audit,S.audit);
 check("body/no-new-unsafe-token",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|by_contra)/.test(B.source));
 const M=JSON.parse(I.actual_metadata["core-meta"].body),diff=JSON.parse(I.actual_metadata["core-diff"].body);
 check("actual/core-identity",M.sha===I.source_commit&&M.tree.sha==="bb019b8d3924233326d437e2400cca66a7ae52bc");
 check("actual/prior-review-ancestry",M.parents.some(p=>p.sha===I.references.prior_receipt.commit));
 for(const k of ["source","api","adapter","status"]){const r=I.references[k],f=diff.files.find(x=>x.filename===r.path);check("actual/current-leaf/"+k,!!f&&f.status==="added"&&f.sha===r.git_blob);}

 const AM=JSON.parse(I.actual_metadata["audit-meta"]?.body||I.actual_metadata["base-meta"].body),AD=JSON.parse(I.actual_metadata["audit-diff"].body);
 check("actual/original-audit-commit",AM.sha===I.audit_commit);
 const AL=AD.files.find(x=>x.filename===I.references.audit.path);
 check("actual/original-audit-leaf",!!AL&&AL.sha===I.references.audit.git_blob);

 const author=JSON.parse(B[I.module.endsWith(".NineFourteenOneThreeObstruction")?"author_cut_report":"author_port_report"]),AC=JSON.parse(B.author_checks),AR=JSON.parse(B.author_receipt),AI=JSON.parse(B.author_inputs),packet=AI.packets[I.module.endsWith(".NineFourteenOneThreeObstruction")?"cut":"port"];
 check("author/actual-current-source-authority",author.reviewed_commit===I.source_commit&&author.source_origin===I.source_commit&&author.source.commit===I.source_commit&&author.source.path===I.references.source.path);
 check("author/actual-original-audit-authority",author.audit_origin===I.audit_commit&&author.audit.commit===I.audit_commit&&author.audit.path===I.references.audit.path);
 pin("author/report-source",B.source,author.source);pin("author/report-audit",B.audit,author.audit);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("author/exact-api/"+k,eq(author[k],A[k]));
 check("author/full-input-source",packet.source===B.source&&packet.audit===B.audit);
 check("author/full-input-identity",packet.source_origin.commit===I.source_commit&&packet.audit_origin.commit===I.audit_commit&&packet.core.sha===I.source_commit);
 check("author/shared147-attributed",author.checks_passed===147&&author.checks_failed===0&&AC.checks_passed===147&&AC.checks_failed===0&&author.check_count_scope.includes("do not sum"));
 check("author/initial-observer-disclosed",JSON.parse(B.author_initial_checks).checks_failed===1&&JSON.parse(B.author_correction).kind==="AUTHOR_CHECKER_ONLY"&&JSON.parse(B.author_correction).source_or_api_changed===false);
 check("author/receipt-shared147",AR.checks_passed===147&&AR.returned_checks_passed===147&&AR.checks_failed===0&&AR.returned_checks_failed===0);
 check("author/receipt-author-origin",AR.author_commit===I.author_commit);
 check("author/receipt-current-source",Object.values(AR.source_cores).includes(I.source_commit));
 for(const r of AR.whole_files){
  const hit=Object.entries(I.references).find(([,q])=>q.path===r.path);
  check("author/whole-receipt-path/"+r.path,!!hit&&r.complete===true);
  if(hit)pin("author/whole-returned/"+hit[0],B[hit[0]],r);
 }
 check("author/whole-nine",AR.whole_files.length===9);
 check("author/sealed-source-literal",B.author_final_source===B.source);
 check("author/sealed-audit-literal",B.author_final_audit===B.audit);
 const aM=JSON.parse(I.actual_metadata["author-meta"].body),fM=JSON.parse(I.actual_metadata["final-meta"].body),aD=JSON.parse(I.actual_metadata["author-diff"].body),fD=JSON.parse(I.actual_metadata["final-diff"].body);
 check("author/actual-commit",aM.sha===I.author_commit&&fM.sha===I.author_final);
 check("author/receipt-only-parent",fM.parents.length===1&&fM.parents[0].sha===I.author_commit);
 check("author/exact-nine-adds",aD.files.length===9&&aD.files.every(x=>x.status==="added"));
 check("author/exact-receipt-add",fD.files.length===1&&fD.files[0].status==="added"&&fD.files[0].filename===I.references.author_receipt.path&&fD.files[0].sha===I.references.author_receipt.git_blob);
 for(const r of AR.whole_files){const z=aD.files.find(x=>x.filename===r.path);check("author/actual-leaf/"+r.path,!!z&&z.sha===r.git_blob);}

 return {schema:"p196-nine-fourteen-one-three-print-adapter-independent-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}
