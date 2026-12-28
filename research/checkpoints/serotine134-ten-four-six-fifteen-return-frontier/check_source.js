function checkTask52(B,I,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=B.source,A=B.audit,ns=I.module,D=JSON.parse(B.donors),E=JSON.parse(B.extension),V=JSON.parse(B.diagnostics),R=JSON.parse(B.residuals),T=JSON.parse(B.status);
 const rawOf=(s,name)=>{const marker="theorem "+name,p=s.indexOf(marker);if(p<0)throw Error("missing theorem "+name);const a=p+marker.length,b=s.indexOf(":= by",a);if(b<0)throw Error("missing proof "+name);return s.slice(a,b);};
 const binders=raw=>{const out=[];let i=0;while(i<raw.length){while(/\s/.test(raw[i]||""))i++;if(raw[i]!== "(")break;let j=i+1,depth=1;for(;j<raw.length&&depth;j++){if(raw[j]==="(")depth++;else if(raw[j]===")")depth--;}if(depth)throw Error("binder balance");const g=raw.slice(i+1,j-1),colon=g.indexOf(":");if(colon<0)throw Error("binder colon");out.push(...g.slice(0,colon).trim().split(/\s+/));i=j;}return out;};
 const declarations=s=>{const ms=[...s.matchAll(/^(?:(private) )?(theorem|def) (\w+)/gm)],out={};for(let i=0;i<ms.length;i++){let end=ms[i+1]?.index??s.length,b=s.slice(ms[i].index,end);const e=b.indexOf("\nend ");if(e>=0)b=b.slice(0,e);b=b.replace(/\n\/--[\s\S]*$/,"").trimEnd();out[ms[i][3]]=b;}return out;};
 const dec=declarations(S),parent44=declarations(B.parent44_source);
 check("seventeen declared ordinary inputs",Object.keys(I.references).length===17&&Object.keys(B).length===17);
 for(const[k,r]of Object.entries(I.references)){check("whole reference "+k,eq(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));check("immutable ordinary origin "+k,/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&!/ORIGINAL_LOG|\.olean$|\.tar$|\.zip$/.test(r.path));}
 check("actual source core",I.source_core===I.references.source.commit&&I.source_core===I.references.audit.commit&&I.actual_core_readback.source_core===I.source_core);
 check("actual source tree",I.actual_core_readback.source_tree===I.source_tree);
 check("actual sole source parent",I.actual_core_readback.parent===I.source_parent);
 check("complete nine source additions",I.actual_core_readback.all9Add===true&&I.actual_core_readback.complete_files.length===9);
 for(const row of I.actual_core_readback.complete_files){const key=Object.keys(I.references).find(k=>I.references[k].commit===I.source_core&&I.references[k].path===row.path);check("actual core leaf "+row.path,!!key&&row.complete_read===true&&row.actual_delta_status==="added"&&row.git_blob===I.references[key].git_blob);}
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("exact four direct imports",eq(imports,T.direct_imports)&&imports.length===4);
 check("exact current namespace",S.includes("namespace "+ns+"\n")&&S.includes("end "+ns+"\n"));
 check("source-only marker",S.includes("SOURCE_ONLY_UNCOMPILED")&&T.status==="SOURCE_ONLY_UNCOMPILED");
 for(const token of ["sorry","admit","unsafe","native_decide","by_contra"])check("no forbidden proof token "+token,!(new RegExp("\\b"+token+"\\b")).test(S));
 for(const setting of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("exact source/audit setting "+setting,S.includes(setting+"\n")&&A.includes(setting+"\n"));
 check("exact declaration count",Object.keys(dec).length===35);
 check("eighteen complete literal donors",D.literal_declaration_count===18&&D.declarations.length===18);
 for(const d of D.declarations){check("donor current body "+d.name,dec[d.name]===d.body);check("donor actual original "+d.name,parent44[d.name]===d.body);check("donor declared digest "+d.name,eq(H(d.body),d.pin));check("donor exact authority "+d.name,d.source_commit===I.references.parent44_source.commit&&d.source_path===I.references.parent44_source.path);}
 check("seventeen newly authored declarations",Object.keys(dec).length-D.declarations.length===17&&D.new_declaration_count===17);
 const raw={},full={},counts={},orders={};const examples=A.split(/^example/m).slice(1);
 check("exact four full audit examples",examples.length===4);
 I.endpoints.forEach((name,index)=>{const n=name.split(".").pop(),r=rawOf(S,n),a=examples[index]?.slice(0,examples[index].indexOf(":= by"));
 raw[name]=r;full[name]=r.trim();orders[name]=binders(r);counts[name]=orders[name].length;
 check("public raw length "+n,r.length===I.raw_type_lengths[name].characters&&H(r).bytes===I.raw_type_lengths[name].utf8_bytes);
 check("byte-literal expanded raw "+n,a===r);
 check("exact explicit callers "+n,eq(orders[name],I.argument_order[name]));
 check("whole explicit audit application "+n,examples[index].includes("  exact "+name+" "+I.argument_order[name].join(" ")+"\n"));
 check("source qualified axiom print "+n,S.split("#print axioms "+name+"\n").length===2);
 check("audit qualified axiom print "+n,A.split("#print axioms "+name+"\n").length===2);});
 check("four public declarations",S.match(/^theorem /gm).length===4&&I.endpoints.length===4);
 check("audit imports current module",A.startsWith("import "+ns+"\n"));
 const parentName="actual196_ten_four_seven_nine_low_second_frontier",childName="actual196_ten_four_seven_nine_closed_low_second_frontier",praw=rawOf(B.parent49_source,parentName),craw=raw[ns+"."+childName];
 check("whole actual Task49 parent",praw===I.parent49_raw_type&&praw===E.parent_raw_type);
 check("whole current wrapper raw",craw===E.current_raw_type);
 check("one conclusion insertion",praw.split(E.frame.before).length===2&&craw.split(E.frame.after).length===2&&E.frame.count===1);
 check("complete parent forward",praw.replace(E.frame.before,()=>E.frame.after)===craw);
 check("complete parent inverse",craw.replace(E.frame.after,()=>E.frame.before)===praw);
 check("exact 4436-byte extension",H(craw).bytes-H(praw).bytes===4436);
 check("original e stays quantified",craw.includes("∀ e : Nat, e ≤ 1 → columnSum p L 3 = 9+5*e"));
 check("original width-eight boundary literal",craw.includes("(W = 8 → c = 1) ∧ a = 0"));
 check("original first-growing alternative literal",craw.includes("[9,14,2+9*a,7+9*b]"));
 check("guarded new return",craw.includes("(b = 0 → c = 1 →"));
 check("new minimum terminal width",craw.includes("∧ 8 ≤ W-1"));
 const returnName="actual196_ten_four_six_fourteen_sixteen_closed_return",rraw=raw[ns+"."+returnName],rconc=rraw.slice(rraw.indexOf("    9 ≤ W"));
 const embedded=E.frame.after.slice(E.frame.after.indexOf("          (")+11,-4);
 const expected=rconc.trim().replace(/\b(k|W|d)\b/g,m=>({k:"((((k-1)-1)-1)-1)",W:"(W-1)",d:"s"})[m]);
 check("full return embedded with exact clock substitution",E.frame.after.includes("("+expected+")"));
 check("closed row strict earlier clock",rraw.includes("((((k-1)-1)-1)-1) < k"));
 check("closed row strictly lower width",rraw.includes("W-1 < W"));
 check("all four returned canonical rows",rraw.match(/Canonical \(orbit 196/g).length===5);
 check("all four returned column joins",rraw.match(/∀ i : Nat, i < W/g).length===4);
 check("all four returned successor widths",rraw.match(/nextWidth/g).length===4);
 check("all eight returned carry arrays",rraw.match(/\[carry \(columnSum/g).length===8);
 check("same return family e zero",rraw.includes("[10,4+9*a2,6+9*b2,5+9*c2]")&&rraw.includes("∧ a2 = 0"));
 check("original e retained in closed cuts",rraw.includes("[5,2,3,7+e]")&&rraw.includes("[2,11,1,3+e]")&&rraw.includes("[0,0,1,1,e]"));
 check("closed input width nine",rraw.includes("    9 ≤ W ∧"));
 check("general width lower eight",raw[ns+".actual196_ten_four_six_fifteen_width_lower"].trim().endsWith("8 ≤ W"));
 check("growing bit exclusion in full incoming",raw[ns+".actual196_ten_four_six_fifteen_incoming"].includes("b = 0 ∧ c = 0 ∧ 7 ≤ L"));
 check("same incoming both-width disjunction",raw[ns+".actual196_ten_four_six_fifteen_incoming"].includes("(L = W ∧")&&raw[ns+".actual196_ten_four_six_fifteen_incoming"].includes("(L+1 = W ∧"));
 check("growing width-seven boundary",raw[ns+".actual196_ten_four_six_fifteen_incoming"].includes("(L = 7 → v = 0)"));
 check("new scalar evidence only",V.schema==="p196-task52-new-bounded-scalar-diagnostics-v1"&&V.cases===58&&V.tested_states===2128&&V.old_cases_replayed===0&&V.counterexamples.length===0);
 check("new saved satisfier count",V.ng_rows.reduce((n,r)=>n+r.satisfiers.length,0)+V.growing_rows.reduce((n,r)=>n+r.satisfiers.length,0)===38);
 check("scalar reproduction excluded",I.input_boundary.includes("without executing the saved scalar diagnostic"));
 check("two exact residual branches",R.remaining_branches.length===2&&R.remaining_branches.every(r=>r.status==="OPEN_ACTUAL_PREDECESSOR_OBLIGATION"));
 check("not a uniform descent claim",R.scope_limit.includes("not a uniform descent")&&T.global_exclusion_claimed===false);
 check("native and independent pending",T.native_acceptance===false&&T.independent_review_pending===true);
 for(const [tag,srcKey,auditKey,revKey]of [["Task44","parent44_source","parent44_audit","parent44_review"],["Task49","parent49_source","parent49_audit","parent49_review"]]){
 const q=JSON.parse(B[revKey]);check(tag+" exact reviewed source",q.reviewed_commit===I.references[srcKey].commit&&q.source_origin_commit===I.references[srcKey].commit);
 check(tag+" exact original audit",q.audit_origin_commit===I.references[auditKey].commit);
 check(tag+" genuine source-only status",q.schema==="p196-independent-source-api-review-v1"&&q.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check(tag+" native unpromoted",q.native_acceptance===false);
 const consumed=tag==="Task44"?["actual196_one_five_ten_eleven_thirteen_incoming"]:["actual196_ten_thirteen_six_fifteen_family_impossible","actual196_ten_four_seven_nine_low_second_frontier"];
 for(const n of consumed){const key=Object.keys(q.raw_public_types).find(k=>k.endsWith("."+n));check(tag+" complete consumed type "+n,!!key&&q.raw_public_types[key]===rawOf(B[srcKey],n)&&q.full_public_types[key]===rawOf(B[srcKey],n).trim()&&q.raw_expanded_types[key]===q.raw_public_types[key]&&q.full_expanded_types[key]===q.full_public_types[key]);}
 }
 return{schema:"p196-task52-current-author-source-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,raw_public_types:raw,full_public_types:full,argument_order:orders,explicit_argument_counts:counts,native_processes:0,retained_suite_executions:0,scalar_diagnostic_reexecutions:0};
}
