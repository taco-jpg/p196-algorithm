function verifyActual267FocusedApplication(input) {
"use strict";
const U=Function(input.utility.body+"\nreturn P196RawDataBytes;")(),checks=[];
const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
const eq=(a,b)=>stable(a)===stable(b),id=x=>U.rawIdentity(U.utf8Encode(x,U.LIMITS.logical_record_bytes)),rec=x=>({bytes:x.bytes,sha256:x.sha256,computed_git_blob:x.computed_git_blob});
function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
const fs=Object.fromEntries(input.files.map(x=>[x.kind,x])),s=fs.lean_source.body,audit=fs.full_imported_audit.body,api=JSON.parse(fs.full_api.body),types=JSON.parse(fs.full_types.body),cone=JSON.parse(fs.source_closure.body);
const parent=input.parent.files.find(x=>x.kind==="lean_source").body,pc=JSON.parse(input.parent.files.find(x=>x.kind==="source_closure").body);
const h=api.target.full_header,ph=input.parent.full_header,gh=input.supplier.full_header,mod=api.target.module,name=api.target.endpoint,oldName="original88_retained_oldest_mask_eight_nongrowth",oldMod=input.parent.module;
const gm="P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement",gn="mask_twenty_four_incoming_profile_with_cut_restriction";
check("input.complete-fixed",id(JSON.stringify(input,null,2)+"\n").computed_git_blob==="f72edde520c296baa8e8ffb644ea285e5d53614c");
check("input.exact-utility",eq(id(input.utility.body),input.utility.identity)&&input.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
check("current.six-complete-identities",input.files.length===6&&input.files.every(x=>eq(id(x.body),x.identity)));
check("current.exact-source-audit",id(s).computed_git_blob==="33642c800b208c25d2cb33a7f030b33a125f6d57"&&id(audit).computed_git_blob==="cdc39b2f83dda094599963579c98343549aae138");
check("parent.exact-source",id(parent).computed_git_blob==="60d53e1ced16aa5979e517e0cf335e5c48fd2330");
check("supplier.exact-source-audit",id(input.supplier.source.body).computed_git_blob==="a4e3855469b9f87bd7bdc05543803fcff46310f1"&&id(input.supplier.audit.body).computed_git_blob==="b305cee4d02f2c2bb1559f29643c12355fe05137");
function caller(t){const p=/^(?:theorem\s+\S+|example)/.exec(t);if(!p)throw Error("header");let i=p[0].length,start=i,names=[],groups=[];while(i<t.length){while(/\s/.test(t[i]||""))i++;if(t[i]===":")return{raw:t.slice(start,i+1),names,groups};if(t[i]!=="(")throw Error("explicit caller");let j=i,d=1;i++;while(d&&i<t.length){if(t[i]==="(")d++;if(t[i]===")")d--;i++;}if(d)throw Error("binder");let g=t.slice(j,i),b=g.slice(1,-1),lev=0,k=-1;for(let z=0;z<b.length;z++){if("([{".includes(b[z]))lev++;else if(")]}".includes(b[z]))lev--;else if(b[z]===":"&&lev===0){k=z;break;}}if(k<0)throw Error("type");names.push(...b.slice(0,k).trim().split(/\s+/));groups.push(g);}throw Error("result");}
const hc=caller(h),old=caller(ph),generic=caller(gh),args=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
check("caller.exact18",eq(hc.names,args)&&hc.raw===old.raw&&eq(hc.groups,old.groups));
check("header.source-and-full-audit",s.split(h+" := by").length===2&&audit.includes(h.replace("theorem "+name,"example")+" := by")&&audit.includes("exact "+mod+"."+name+"\n    "+args.join(" ")));
check("types.complete",types.target.full_header===h&&types.target.full_audit===audit&&types.parent_full18_header===ph&&types.supplier_full25_header===gh);
const ext=" ∧\n                (sb = 0 → sc = 0 → sd = 1 → se = 1 → sf = 0 →\n                  carry (columnSum s1 S1) (S1-4) ≤\n                    carry (columnSum s1 S1) (S1-3))",renamed=ph.replace("theorem "+oldName,"theorem "+name);
check("header.single-innermost-extension",h===renamed.slice(0,-3)+ext+renamed.slice(-3));
const oldCtor=input.parent.constructor,newCtor=api.retention.new_constructor,ot=oldCtor.slice(1,-1).split(/,\s*/),nt=newCtor.slice(1,-1).split(/,\s*/);
check("tuple.literal266-prefix",ot.length===269&&nt.length===270&&eq(ot.slice(0,3),["hPrior","hAge","hFirst"])&&eq(nt.slice(0,269),ot));
check("tuple.one-proof-appended",newCtor===oldCtor.slice(0,-1)+", hMaskTwentyFourCuts⟩"&&s.includes("  exact "+newCtor+"\n"));
check("tuple.literal-old-elimination",s.includes("obtain ⟨"+ot.slice(3).join(", ")+"⟩ := hSelected"));
const witnesses=["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z","r","R","s","S","sa","sb","sc","sd","se","sf","sg","s1","S1","s2","S2","s3","S3","s4","S4"];
check("tuple.same35",eq(api.retention.same_witness_names,witnesses)&&api.retention.old_witnesses===35&&api.retention.total_witnesses===35&&witnesses.every(w=>ot.includes(w)));
const proof=s.slice(s.indexOf(h)+h.length);
check("parent.single-full18-call",proof.split(oldMod+"."+oldName).length===2&&proof.includes(oldMod+"."+oldName+"\n      "+args.join(" ")));
function tokens(t){let d=0,acc="",out=[];for(const c of t){if(c==="(")d++;if(c===")")d--;if(/\s/.test(c)&&d===0){if(acc){out.push(acc);acc="";}}else acc+=c;}if(acc)out.push(acc);if(d)throw Error("call");return out;}
const supplier=gm+"."+gn,start=proof.indexOf(supplier)+supplier.length,end=proof.indexOf("    rcases hProfile",start),actual=tokens(proof.slice(start,end).trim());
const expect=["(columnSum s3 S3)","(columnSum s2 S2)","(columnSum s1 S1)","(columnSum s S)","S3","S2","S1","S","hs3Adm","hs2Adm","hs1Adm","hs3Width","hs2Width","hs1Width","hs3Join","hs2Join","hs1Join","hSRoom","hS0","hS1","hS2","hS3","hS4","hS5","hS6"];
check("supplier.single-literal25-call",eq(actual,expect)&&proof.split(supplier).length===2);
check("supplier.complete25-order",eq(generic.names,["x","p","q","t","X","P","Q","T","hx","hp","hq","hXP","hPQ","hQT","hxp","hpq","hqt","hT","h0","h1","h2","h3","h4","h5","h6"]));
check("supplier.public-full-type",input.supplier.source.body.includes(gh+" := by")&&input.supplier.audit.body.includes(gh.replace("theorem "+gn,"example")+" := by"));
check("width.internal-room",h.includes("22 ≤ S")&&proof.includes("have hSRoom : 8 ≤ S := Nat.le_trans (by decide : 8 ≤ 22) hSLarge"));
for(const [n,k]of [[1,26],[2,27],[3,28],[4,29]])check("physical.time.s"+n,h.includes("Canonical (orbit 196 (t-"+k+")) s"+n+" S"+n));
for(const n of [1,2,3]){const r="s"+n,W="S"+n,o=n===1?"s":"s"+(n-1),T=n===1?"S":"S"+(n-1);check("physical.full-edge.s"+n,h.includes("Admissible "+W+" (columnSum "+r+" "+W+")")&&h.includes("nextWidth (columnSum "+r+" "+W+") "+W+" = "+T)&&h.includes("∀ j, j < "+T+" → nextColumns (columnSum "+r+" "+W+") "+W+" j = columnSum "+o+" "+T+" j"));}
check("physical.no-new-row-or-clock",api.retention.new_canonical_rows===0&&api.retention.new_selected_witnesses===0&&api.conclusion.first_clock_selected===false&&!/\b(canonical_predecessor|obtain_canonical|canonicalPredecessor|Classical.choose|subst)\b/.test(proof));
check("target.sa0-retained",h.includes("sa = 0")&&proof.includes("simpa only [hFirstBitZero,Nat.mul_zero,Nat.add_zero] using hS1Raw"));
check("target.exact-five-guards",proof.includes("intro hbZero hcZero hdOne heOne hfZero")&&eq(api.conclusion.guard,["sb=0","sc=0","sd=1","se=1","sf=0"]));
for(const[j,v]of [10,4,6,6,13,16,8].entries())check("target.actual-cell."+j,proof.includes("have hS"+j+" : columnSum s S "+j+" = "+v)&&proof.includes("congrArg (fun xs : List Nat => xs.getD "+j+" 0) hSCoefficients"));
check("target.sixth16",proof.includes("simpa only [heOne,Nat.mul_one,Nat.reduceAdd] using hS5Raw"));
check("cases.both-preserved",proof.includes("rcases hProfile with hNG | hG")&&api.conclusion.mask_excluded===false);
check("nongrowing.complete-pattern",proof.includes("obtain ⟨_hClock, _hWidth, _hCoefficients, _hLow, hHigh⟩ := hNG")&&gh.includes("[0,0,0,0,0,1,0,1]"));
check("growing.complete-pattern",proof.includes("obtain ⟨_hClock, _hWidth, qa, qb, qc, qd, qz, qr,\n        _ha, _hb, _hc, _hd, _hz, _hr, hHigh,\n        _hCoefficients, _hLow, _hZD, _hZR, hCB⟩ := hG")&&gh.includes("[1,1,a,b,c,d,z,r]")&&gh.includes("z ≤ d ∧ z ≤ r ∧ c ≤ b"));
check("cuts.actual-index3",proof.split("congrArg (fun xs : List Nat => xs.getD 3 0) hHigh").length===3&&proof.includes("carry (columnSum s1 S1) (S1-3) = 0")&&proof.includes("carry (columnSum s1 S1) (S1-3) = qb"));
check("cuts.actual-index4",proof.split("congrArg (fun xs : List Nat => xs.getD 4 0) hHigh").length===3&&proof.includes("carry (columnSum s1 S1) (S1-4) = 0")&&proof.includes("carry (columnSum s1 S1) (S1-4) = qc"));
check("cuts.exact-conclusion",api.conclusion.exact_actual_cuts==="carry (columnSum s1 S1) (S1-4) ≤ carry (columnSum s1 S1) (S1-3)"&&api.actual_application.new_canonical_proof_calls===0);
const imports=t=>[...t.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
check("imports.source-and-audit",eq(imports(s),[oldMod,gm])&&eq(imports(audit),[mod]));
check("options.literal-parent",eq(s.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm)));
check("endpoint.one-public",s.includes("namespace "+mod)&&(s.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example/gm)||[]).length===1&&!(s.match(/^private theorem/gm)||[]).length);
check("axiom-print.exact",s.includes("#print axioms "+name)&&audit.includes("#print axioms "+mod+"."+name));
const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("source.no-proof-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|partial|by_contra)\b/.test(code));
const inv=input.inverse;
function inverse(p){let f=p.before,b=p.after;for(const x of p.stages){if(f.slice(x.offset,x.offset+x.find.length)!==x.find)return false;f=f.slice(0,x.offset)+x.replace+f.slice(x.offset+x.find.length);}for(const x of [...p.stages].reverse()){if(b.slice(x.offset,x.offset+x.replace.length)!==x.replace)return false;b=b.slice(0,x.offset)+x.find+b.slice(x.offset+x.replace.length);}return f===p.after&&b===p.before;}
check("inverse.six-whole-creations",inv.pairs.length===6&&inv.pairs.every(p=>p.before===""&&inverse(p)&&eq(id(p.after),p.after_identity)&&input.files.find(x=>x.path===p.path).body===p.after));
check("inverse.full-header",inverse(inv.full_header)&&inv.full_header.before===ph&&inv.full_header.after===h);
check("inverse.full-constructor",inverse(inv.full_constructor)&&inv.full_constructor.before===oldCtor&&inv.full_constructor.after===newCtor);
check("inverse.coefficient",inverse(inv.coefficient_preparation)&&parent.includes(inv.coefficient_preparation.before)&&s.includes(inv.coefficient_preparation.after));
const op=inv.literal_opens;check("inverse.literal-opens",op.before===op.after&&parent.slice(op.donor_offset,op.donor_offset+op.before.length)===op.before&&s.slice(op.selected_offset,op.selected_offset+op.after.length)===op.after);
check("inverse.exact-counts",eq(inv.counts,{whole_creation_pairs:6,creation_stages:6,header_stages:2,constructor_stages:1,coefficient_stages:1,literal_open_copy:1}));
const modules=new Map(input.sources.map(x=>[x.module,x])),edges=[];let hashes=true,imps=true,closed=true;
for(const row of input.sources){hashes=hashes&&eq(id(row.body),rec(row));const actual=imports(row.body);imps=imps&&eq(actual,row.imports);for(const dep of actual)if(dep.startsWith("P196")){closed=closed&&modules.has(dep);edges.push({from:row.module,to:dep});}}
check("cone.whole74-identities",input.sources.length===74&&modules.size===74&&hashes);
check("cone.all-import-metadata",imps&&closed);
const edgeKey=es=>es.map(e=>e.from+" -> "+e.to).sort();
check("cone.complete115-edges",eq(edgeKey(edges),edgeKey(cone.edges))&&edges.length===115&&cone.project_nodes===74&&cone.project_edges===115);
check("cone.literal72-old-nodes112-edges",eq(cone.nodes.slice(0,72),pc.nodes)&&eq(cone.edges.slice(0,112),pc.edges));
const order=new Map(cone.topological_build_order.map((m,i)=>[m,i]));
check("cone.topological-order",order.size===74&&edges.every(e=>order.get(e.to)<order.get(e.from)));
check("cone.only-two-new-sources",eq(cone.selected_new_dependency_order,[gm,mod]));
const k=input.known_inherited_supplier_failure.record,n4=modules.get(k.module);
check("N4.actual-failure-retained",n4.computed_git_blob==="673f66619f52acd35fedf116da3c52bd00d17335"&&k.observed_original_outcome==="N4_FIRST_COMPILE_EXIT1_NO_ACCEPTED_MODULE_SPATIAL_NOT_STARTED");
check("N4.no-silent-repair-selection",k.repair_source==="3d02955862ed2cd7ce231e2959026833ff5b79ff"&&k.repair_status==="SOURCE_ONLY_UNCOMPILED"&&k.repair_not_silently_selected_here===true&&!input.sources.some(x=>x.computed_git_blob===k.repair_source));
check("N4.explicit-metadata-boundary",eq(api.known_inherited_supplier_failure,k)&&eq(cone.known_inherited_supplier_failure,k)&&k.historical_node_status_is_not_current_acceptance===true&&k.future_native_requires_explicit_effective_supplier_selection===true);
check("status.source-only",api.native===null&&api.runtime===null&&api.base_commit===null&&api.target.native===null&&api.target.object===null&&cone.native===null&&input.execution.lean===null&&input.execution.native===null&&input.execution.provider===null&&input.execution.ref===null);
return{schema:"p196-actual267-focused-application-peer-checks-v1",status:"PASS_SOURCE_ONLY_NEW_APPLICATION",passed:checks.length,failed:0,checks,scope:{full_arguments:18,old_selected_terms:266,new_selected_terms:267,same_witnesses:35,project_nodes:74,project_edges:115},qualification:{generic_proof_repeated:false,older74_source_proof_suite_repeated:false,source_identity_and_import_metadata_checked:true,historical_N4_failure_retained:true,new_native_acceptance:false,provider_native_or_ref_action:false}};
}
