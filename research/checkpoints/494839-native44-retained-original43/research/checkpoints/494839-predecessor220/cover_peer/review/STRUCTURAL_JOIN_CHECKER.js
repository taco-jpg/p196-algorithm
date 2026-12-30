function checkCoverStructuralJoins(E,H){
const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const old=E.old,current=E.current,source=E.source.text,snapshot=E.snapshot,T="Terminal22Selected16Fresh.forced24_0Tree";
check("source.identity",H.pin(source).git_blob===E.source.pin.git_blob);
check("data.identity",H.pin(E.data.text).git_blob===E.data.pin.git_blob&&snapshot.original_text_pin.git_blob===E.data.pin.git_blob);
check("counts.268_260_8",current.length===268&&current.filter(x=>x.private).length===260&&current.filter(x=>!x.private).length===8);
check("imports.unchanged",eq(E.original.text.split("\n").filter(x=>x.startsWith("import ")),source.split("\n").filter(x=>x.startsWith("import "))));
check("options.unchanged",eq(E.original.text.split("\n").filter(x=>x.startsWith("set_option ")),source.split("\n").filter(x=>x.startsWith("set_option "))));
for(const d of old){const n=current.find(x=>x.name===d.name&&!x.private);check("public.exists."+d.name,!!n);check("public.type."+d.name,n?.type===d.type);if(d.name!=="source_projection_check"){check("public.full."+d.name,n?.full===d.full);check("public.body."+d.name,n?.body===d.body);}}
const pathText=p=>"["+[...p].map(x=>x==="0"?"false":"true").join(",")+"]",name=p=>"projectionAt_"+(p||"root"),nodeName=p=>p?`(subtreeAt ${pathText(p)} ${T})`:T;
const certs=current.filter(x=>x.private&&x.name.startsWith("projectionAt_")),cm=new Map(certs.map(x=>[x.name,x]));
check("certificate255_unique",certs.length===255&&cm.size===255);
const seen=new Set();
for(const leaf of snapshot.leafNodes){
 const id=name(leaf.path),d=cm.get(id),expected=`private theorem ${id} :\n    allValues projectionB ${nodeName(leaf.path)}=true := by\n  decide +kernel`;
 check("leaf.exists."+leaf.path,!!d);
 check("leaf.complete_declaration."+leaf.path,d?.full===expected);
 check("leaf.depth7."+leaf.path,leaf.path.length===7&&/^[01]+$/.test(leaf.path));
 check("leaf.34or35."+leaf.path,leaf.count===34||leaf.count===35);
 seen.add(id);
}
for(const parent of snapshot.parentNodes){
 const id=name(parent.path),d=cm.get(id),left=cm.get(name(parent.left)),right=cm.get(name(parent.right));
 const expected=`private theorem ${id} :\n    allValues projectionB ${nodeName(parent.path)}=true := by\n  change allValues projectionB (.node ${nodeName(parent.left)} ${JSON.stringify(parent.row)} ${nodeName(parent.right)})=true\n  exact allValues_node _ _ _ _ ${name(parent.left)}\n    (by decide +kernel) ${name(parent.right)}`;
 check("parent.exists."+(parent.path||"root"),!!d);
 check("parent.complete_source_join."+(parent.path||"root"),d?.full===expected);
 check("parent.exact_children."+(parent.path||"root"),parent.left===parent.path+"0"&&parent.right===parent.path+"1");
 check("parent.references_prior_proofs."+(parent.path||"root"),!!left&&!!right&&left.start<d.start&&right.start<d.start);
 check("parent.source_row15."+(parent.path||"root"),parent.row.length===15);
 seen.add(id);
}
check("certificate.path_coverage",seen.size===255&&certs.every(x=>seen.has(x.name)));
check("tree4504_complete_decomposition",snapshot.root_count===4504&&snapshot.leaf_count_sum===4377&&snapshot.parentNodes.length===127&&snapshot.leaf_count_sum+snapshot.parentNodes.length===snapshot.root_count);
check("tree128_bounded",snapshot.leafNodes.length===128&&snapshot.leafNodes.filter(x=>x.count===34).length===103&&snapshot.leafNodes.filter(x=>x.count===35).length===25);
const auditLines=E.original.text.split("\n").filter(x=>x.startsWith("#print axioms "));
check("audits.exact_order",eq(auditLines,source.split("\n").filter(x=>x.startsWith("#print axioms "))));
for(const line of auditLines){const a=source.indexOf(line),nm=line.slice("#print axioms ".length),d=current.find(x=>x.name===nm),next=current.find(x=>x.start>d.start);check("audit.one."+nm,source.split(line).length===2);check("audit.immediately_after."+nm,a>d.end&&source.slice(d.end,a).trim()===""&&(!next||a<next.start));}
const publicProof=current.find(x=>x.name==="source_projection_check");
check("public.final_membership_bridge",publicProof?.body===` by\n  apply List.all_eq_true.mpr\n  intro q hq\n  exact allValues_mem projectionB ${T}\n    projectionAt_root q hq`);
const additions=current.filter(x=>x.private&&!x.name.startsWith("projectionAt_")).map(x=>x.name);
check("helpers.exact5",eq(additions,["allValues","allValues_mem","allValues_node","subtreeAt","projectionB"]));
check("no_private_data_reference",!source.includes("forced24_0Piece"));
check("no_new_axiom_placeholder",!/\b(sorry|admit)\b|\n(?:private )?axiom\s/.test(source));
check("no_other_research_evaluation",E.operation_counts.physical_predicate===0&&E.operation_counts.native===0&&E.operation_counts.author_emitter===0&&E.operation_counts.original_endpoint===0);
return {schema:"p196.head13.cover.independent_structural_join_comparison.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,failed:rows.filter(x=>!x.pass).length,source:E.source.pin,data:E.data.pin,public_statements:8,private_declarations:260,kernel_leaf_goals:128,parent_compositions:127,old_full_bodies_preserved:7,audits:6,scope:"SOURCE_LITERAL_AND_PROOF_BODY_COMPARISON_ONLY",generic_helper_elaboration:"SEPARATE_REVIEW_REQUIRED",operation_counts:E.operation_counts,rows};
}
