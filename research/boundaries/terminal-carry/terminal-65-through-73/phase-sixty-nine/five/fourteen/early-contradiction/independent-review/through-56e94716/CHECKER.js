function checkR14Early(api,index,inv,pure,actual,manifest,selection,ledger,record,hash){
const out=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const c=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const pin=p=>({git_blob:p?.git_blob,bytes:p?.bytes,sha256:p?.sha256});
const sm=new Map(api.whole_sources.map(x=>[x.module,x])),nm=new Map(api.current_boundary.nodes.map(x=>[x.module,x])),pm=new Map(manifest.providers.map(x=>[x.module,x])),cm=new Map(selection.subjects.map(x=>[x.module,x])),dm=new Map(record.source_dispositions.map(x=>[x.module,x])),used=new Set(ledger.consumed_source_ids);
const imports=t=>[...t.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);const audits=t=>[...t.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[0].trim());
function header(t){let d=0,comment=0,str=false,line=false;for(let i=0;i<t.length;i++){const ch=t[i],two=t.slice(i,i+2);if(line){if(ch==="\n")line=false;continue;}if(comment){if(two==="/-"){comment++;i++;}else if(two==="-/"){comment--;i++;}continue;}if(str){if(ch==="\\")i++;else if(ch==='"')str=false;continue;}if(two==="--"){line=true;i++;continue;}if(two==="/-"){comment=1;i++;continue;}if(ch==='"'){str=true;continue;}if("([{".includes(ch)){d++;continue;}if(")]}".includes(ch)){d--;continue;}if(d===0){if(two===":="){if(/^(?:private\s+)?theorem\b/.test(t)&&t.includes(":= by")&&!/^:=\s*by\b/.test(t.slice(i)))continue;return t.slice(0,i).trimEnd();}if(t.slice(i,i+5)==="where"&&!/[A-Za-z0-9_.]/.test(t[i-1]||"")&&!/[A-Za-z0-9_]/.test(t[i+5]||""))return t.slice(0,i).trimEnd();if(ch==="\n"&&/^\s*\|/.test(t.slice(i+1)))return t.slice(0,i).trimEnd();}}return t.trimEnd();}
c("two_subjects",api.subjects.length===2&&index.subjects.length===2);c("whole_unique",sm.size===api.whole_sources.length);
for(let i=0;i<2;i++){const s=api.subjects[i],raw=i?actual:pure,k="own."+i;
c(k+".raw",raw===s.full_source);c(k+".hash",eq(hash(raw),pin(s.source)));c(k+".whole",sm.get(s.module)?.full_source===raw);c(k+".imports",eq(imports(raw),s.imports));c(k+".options",eq(raw.split("\n").filter(l=>l.startsWith("set_option ")),s.options));c(k+".audits",eq(audits(raw),s.audits.map(x=>x.command)));c(k+".audit_names",s.audits.every(x=>api.own_declarations.some(d=>d.module===s.module&&d.name===x.name&&d.qualified_name===x.qualified_name&&d.visibility==="public")));c(k+".index",eq(pin(index.subjects[i].source),pin(s.source))&&eq(index.subjects[i].imports,s.imports)&&eq(index.subjects[i].audits,s.audits));c(k+".no_placeholder",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(raw));c(k+".outside63",!cm.has(s.module));c(k+".fresh",!used.has(s.source.git_blob));}
c("audits10_7",api.subjects[0].audits.length===10&&api.subjects[1].audits.length===7);
for(const s of api.whole_sources){const k="source."+s.module;c(k+".hash",eq(hash(s.full_source),pin(s.source)));c(k+".imports",eq(imports(s.full_source),s.imports));c(k+".node",eq(pin(nm.get(s.module)?.source),pin(s.source)));}
for(const [group,ds] of [["own",api.own_declarations],["retained",api.retained_defining_contracts],["direct",api.direct_contracts]])for(let i=0;i<ds.length;i++){const d=ds[i],s=sm.get(d.module),k="decl."+group+"."+i+"."+d.qualified_name;c(k+".source",!!s&&eq(pin(s.source),pin(d.source)));c(k+".full_body",!!s&&s.full_source.includes(d.full_declaration));c(k+".offset",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);c(k+".identity",eq(hash(d.full_declaration),pin(d.declaration_identity)));const h=header(d.full_declaration);const typeOk=h===d.full_type||(d.kind==="structure"&&d.full_type===d.full_declaration.trimEnd());c(k+".full_type",typeOk,typeOk?undefined:{computed:h,recorded:d.full_type});c(k+".name",d.full_declaration.startsWith((d.visibility==="private"?"private ":"")+d.kind+" "+d.name));}
c("own29",api.own_declarations.length===29);

for(const b of api.direct_private_helper_bindings){const k="alias."+b.local_alias,bs=sm.get(b.binding_module),ts=sm.get(b.target_module);c(k+".binding",!!bs&&eq(pin(bs.source),pin(b.binding_source))&&bs.full_source.includes(b.full_binding));c(k+".target",!!ts&&eq(pin(ts.source),pin(b.target_source))&&ts.full_source.includes(b.target_declaration.full_declaration));c(k+".private",b.target_declaration.visibility==="private");c(k+".module",b.full_binding.includes(String.fromCharCode(96)+b.target_module));c(k+".name",b.full_binding.includes(String.fromCharCode(96)+b.target_qualified_name));c(k+".local",actual.includes(b.local_declaration.full_declaration)&&b.local_declaration.full_declaration.includes(":= "+b.alias));c(k+".not_audited",!audits(actual).includes("#print axioms "+b.local_alias));}
const topo=api.current_boundary.topological_modules,pos=new Map(topo.map((m,i)=>[m,i])),statuses={};c("graph.unique",nm.size===api.current_boundary.nodes.length);c("graph.topology",topo.length===nm.size&&new Set(topo).size===nm.size&&topo.every(n=>nm.has(n)));c("graph.missing_cycle",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
for(const n of api.current_boundary.nodes){const k="node."+n.module;statuses[n.status]=(statuses[n.status]||0)+1;if(n.status==="ACCEPTED1073_RESTORE_ONLY"){const p=pm.get(n.module);c(k+".accepted_source",!!p&&eq(pin(p.source),pin(n.source)));c(k+".accepted_object",!!p&&eq(p.object,n.accepted_object));c(k+".accepted_imports",!!p&&eq(p.imports,n.imports));c(k+".registry",n.authority.git_blob==="6d8c7a26a398814bc7a44013688b59583fd61bf7");}else{c(k+".unconsumed",!used.has(n.source.git_blob));if(n.status==="FROZEN_NATIVE63_SOURCE_OUTCOME_UNASSESSED"){const s=cm.get(n.module),d=dm.get(n.module);c(k+".selected63",!!s&&eq(pin(s.source),pin(n.source))&&eq(s.imports,n.imports));c(k+".explicit62_uninvoked",!!d&&eq(pin(d.source),pin(n.source))&&d.status==="EXPLICIT_UNINVOKED_PREENTRY"&&d.original_invocations===0);}else{c(k+".outside63",!cm.has(n.module));c(k+".whole_pending",sm.has(n.module));}}for(const dep of n.imports){if(dep.startsWith("P196.")){c(k+".import."+dep,nm.has(dep));c(k+".order."+dep,pos.get(dep)<pos.get(n.module));}else c(k+".sdk."+dep,api.current_boundary.sdk_modules.includes(dep));}}
c("graph.counts",eq(statuses,api.current_boundary.status_counts));const sorted=x=>x.map(e=>JSON.stringify({from:e.from,to:e.to,kind:e.kind})).sort();const expected=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));c("graph.edges",eq(sorted(expected),sorted(api.current_boundary.edges)));const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of nm.get(m).imports)if(nm.has(d))walk(d);}api.subjects.forEach(s=>walk(s.module));c("graph.reachable",seen.size===nm.size);

c("inverse.two_additions",inv.operations.length===2&&inv.before.paths_absent===true&&inv.prior_source_edits===0);
for(const op of inv.operations){const s=api.subjects.find(x=>x.source.git_blob===op.after.git_blob),k="inverse."+op.path;c(k+".subject",!!s);c(k+".path",!!s&&op.path===s.module.replaceAll(".","/")+".lean");c(k+".whole",!!s&&op.full_after===s.full_source&&eq(hash(op.full_after),pin(op.after)));c(k+".reverse",op.operation==="ADD_NEW_SOURCE"&&op.reverse.operation==="REMOVE_EXACT_NEW_SOURCE"&&eq(pin(op.reverse.expected),pin(op.after)));}
for(const [label,h,current] of [["pure",inv.staged_pure,pure],["actual",inv.staged_actual,actual]]){c("partial."+label+".before",eq(hash(h.full_before),pin(h.before)));c("partial."+label+".after",h.full_after===current&&eq(hash(h.full_after),pin(h.after)));}
const sp=inv.staged_pure,sa=inv.staged_actual;
const addedShape=api.own_declarations.find(d=>d.name==="fourteen_shape");
const restoredPure=pure.replace("\n"+addedShape.full_declaration,"").replace("#print axioms fourteen_shape\n","");
c("partial.pure.exact_two_additions",restoredPure===sp.full_before);
const common=sa.full_before.slice(0,sa.full_before.length-sa.before_suffix.length);
c("partial.actual.before_suffix",sa.full_before.endsWith(sa.before_suffix));
c("partial.actual.prefix_hash",eq(hash(common),pin(sa.unchanged_prefix_identity)));
c("partial.actual.forward",common+sa.after_suffix===actual);
c("partial.actual.reverse",actual.slice(0,common.length)+sa.before_suffix===sa.full_before);
const norm=s=>s.replace(/\s+/g," ").trim();
const ownStruct=api.own_declarations.find(d=>d.name==="OriginalProfile");
const parentStruct=api.direct_contracts.find(d=>d.qualified_name==="W20ScalarT240.Terminal69FiveFourteenNextThirteen.OriginalProfile");
c("caller.profile_binders",norm(ownStruct.full_type)===norm(parentStruct.full_type));
const ownCaller=api.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_profile");
const parentCaller=api.direct_contracts.find(d=>d.qualified_name==="W20ScalarT240.Terminal69FiveFourteenNextThirteen.caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile");
c("caller.original_full_type",norm(ownCaller.full_type.replace(ownCaller.name,parentCaller.name))===norm(parentCaller.full_type));
const ex=[...ownCaller.full_type.matchAll(/∃\s+([A-Za-z0-9_ ]+)\s*:\s*(?:Fin\s+(?:2|19)|Nat)\s*,/g)].flatMap(m=>m[1].trim().split(/\s+/));
const incoming=ownCaller.full_declaration.match(/obtain ⟨([^⟩]+)⟩ :=/)[1].split(",").map(x=>x.trim());
const outgoing=ownCaller.full_declaration.match(/exact ⟨([^⟩]+)⟩/)[1].split(",").map(x=>x.trim());
c("caller.105",ex.length===105);c("caller.input_tuple",eq(incoming,ex.concat("old")));c("caller.output_tuple",eq(outgoing,ex.concat("profile")));
c("caller.same_parent_field",ownStruct.full_declaration.includes("prior : Terminal69FiveFourteenNextThirteen.OriginalProfile width rows base "+ex.join(" ")));
c("caller.literal_old_retention",actual.includes("exact { prior:=old,fourteen_excluded:=excluded,selected:=selected }"));
c("caller.no_width_hypothesis",!ownCaller.full_type.includes("(hw"));
c("caller.same_source_width",actual.includes("profile_columns width rows hc base hb early.source.width_nine"));
c("caller.same_tail",actual.includes("old.fourteen_trace five fourteen"));
for(const [id,phrase] of [
["old71","have cut71 : H rows base 71 8=0 := tail.c71cut.symm.trans tail.selected.1"],
["old73","have cut73 : H rows base 73 7=0 := tail.e73cut.symm.trans tail.selected.2.1"],
["early71","have same71 : E71.val=0 := early.J71cut.trans cut71"],
["early69","have cut69 : H rows base 69 8=0 := early.J69cut.symm.trans shape.1"],
["value69","have r14 : r69=14 := early.rvalue.trans fourteen"]
])c("same."+id,actual.includes(phrase));
for(const [label,t,k] of [["N69",69,9],["N70",70,9],["N71",71,9],["N72",72,9]])c("fresh."+label,actual.includes(label+"cut : "+label+".val=H rows base "+t+" "+k));
for(const [t,n,r] of [[69,9,9],[70,9,9],[71,9,9],[72,9,8]])c("crop."+t,actual.includes("width rows hc base hb "+t+" (by decide) (by decide) "+n+" (by decide) hw9 "+r+" (by decide)"));
for(const [label,t,i] of [["s69",69,8],["s70",70,8],["s71",71,8],["s72",72,8],["s73",73,7]])c("value."+label,actual.includes(label+"=(Q rows base "+t+").getD "+i+" 0"));
c("terminal.no_fin73",!actual.includes("N73")&&actual.includes("link73 : H rows base 73 7=(s73+H rows base 73 8)/10"));
c("terminal.upper_from_same_gate",actual.includes("have gate73 : (s73+H rows base 73 8)/10=0 := col.link73.symm.trans col.old73\n  have upper73 : s73≤9 := by omega"));
c("terminal.public_selected",ownStruct.full_declaration.includes("selected : (Q rows base 69).getD 6 0=5 →\n    9≤width ∧ (Q rows base 69).getD 7 0=13 ∧ H rows base 69 8=0"));
c("terminal.no_trap",!/\b(?:moving_no_trap|shifted_no_trap|column_no_high_dead_end|moving_no_dual_trap)\b/.test(actual));
const profileType=api.own_declarations.find(d=>d.name==="ColumnProfile").full_type;
c("column.five_nats_four_bits",profileType.includes("(s69 s70 s71 s72 s73 : Nat) (N69 N70 N71 N72 : Fin 2)"));
for(const [name,line] of [
["image69_ninth","(step 69 [12,10,1,2,11,9,5,14,s] a).getD 8 0=ninth70 s a"],
["image70_ninth","(step 70 [5,1,3,5,2,9,12,8,s] a).getD 8 0=ninth71 s a"],
["image71_ninth","(step 71 [13,6,4,8,7,12,2,11,s] a).getD 8 0=ninth72 s a"],
["image72_eighth","(step 72 [7,13,8,16,15,4,6,2,s] a).getD 7 0=eighth73 s a"]
]){const d=api.own_declarations.find(x=>x.name===name);c("image."+name,d.full_declaration.includes(line)&&d.full_declaration.endsWith(":= by\n  rfl\n"));}
const ownNames=new Set(api.subjects.map(s=>s.module));
c("graph.only_selected_external",api.current_boundary.nodes.every(n=>n.status==="ACCEPTED1073_RESTORE_ONLY"||ownNames.has(n.module)||n.status==="FROZEN_NATIVE63_SOURCE_OUTCOME_UNASSESSED"));
c("graph.exact_counts",statuses.ACCEPTED1073_RESTORE_ONLY===545&&statuses.FROZEN_NATIVE63_SOURCE_OUTCOME_UNASSESSED===46&&statuses.SOURCE_ONLY_OWN_OUTSIDE_NATIVE63===2);
const memberships=api.current_boundary.selection_membership;
c("selected.membership_count",memberships.length===46);
for(const m of memberships){const s=selection.subjects[m.index],k="selected.member."+m.index;c(k+".exact",!!s&&s.module===m.module&&eq(pin(s.source),pin(m.source))&&eq(s.imports,m.imports));c(k+".node",nm.get(m.module)?.status==="FROZEN_NATIVE63_SOURCE_OUTCOME_UNASSESSED");}
const excludedNames=["Terminal69FiveThirteenLateOne","Terminal69FiveThirteenNextSixth","Terminal69FiveSeventhEightSixth","Terminal69FiveSeventhIncoming"];
c("graph.no_later_chain",api.current_boundary.nodes.every(n=>!excludedNames.some(x=>n.module.includes(x))));
c("metadata.four_complete_types",api.metadata_ancestry.retained_type_corrections.length===4);
for(const correction of api.metadata_ancestry.retained_type_corrections){const d=api.retained_defining_contracts.find(x=>x.qualified_name===correction.qualified_name);c("metadata."+correction.qualified_name,!!d&&d.full_type===correction.after&&eq(pin(d.source),pin(correction.source))&&eq(pin(d.declaration_identity),pin(correction.declaration_identity)));}
const reb=api.metadata_ancestry.current_source_rebindings;
c("metadata.current_measured_binding",reb.length===1&&reb[0].current_source.git_blob==="6df38e412bb7086bfb3898e8925cf655cf99c4e1"&&nm.get(reb[0].module)?.source.git_blob===reb[0].current_source.git_blob);
c("canonical1073_756",manifest.provider_count===1073&&ledger.count===756);
return {schema:"P196_R14_EARLY_CONTRADICTION_INDEPENDENT_STATIC_V1",counts:{checks:out.length,passed:out.filter(x=>x.pass).length,findings:out.filter(x=>!x.pass).length},checks:out,findings:out.filter(x=>!x.pass),statuses,caller_witnesses:ex};
}
