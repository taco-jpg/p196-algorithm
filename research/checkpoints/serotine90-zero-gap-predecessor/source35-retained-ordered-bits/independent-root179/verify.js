function verifyOrderedBitsRoot(E){
 const U=Function(E.byte_utility+";return P196RawDataBytes;")(),packet=JSON.parse(E.packet_raw),files=Object.fromEntries(packet.files.map(f=>[f.path,f.content])),checks=[];
 const ok=(c,s)=>{if(!c)throw Error(s);checks.push(s);},eq=(a,b,s)=>ok(U.equalLosslessValues(a,b),s),id=x=>U.rawIdentity(U.utf8Encode(x));
 for(const f of packet.files)eq(id(f.content),{bytes:f.bytes,computed_git_blob:f.git_blob,sha256:f.sha256},"whole packet member "+f.path);
 const P=Function(files["checking/LEAN_STRUCTURE.js"]+";return {declaration,maskComments,normalized};")();
 const src=files["source/Source35RetainedA17OrderedBits.lean"],donor=files["donors/ReturnedFourthParentBitZero.lean"];
 eq(id(src).computed_git_blob,"8d757fe9e24e27360cf8715746ef5acfc1a84c02","selected full source");
 const names=["incoming_ten_thirteen_six_zero_false","actual_ten_thirteen_six_zero_false","same_retained_source35_ordered_bits"],decls=names.map(n=>P.declaration(src,n)),types=JSON.parse(files["bindings/FULL_EXPECTED_TYPES.json"]);
 eq(decls.map(d=>d.arguments.length),[5,7,13],"complete public5/7/13 interfaces");
 for(let i=0;i<3;i++){eq(decls[i].header,types.publics[i].full_header,"complete literal type "+names[i]);eq(decls[i].arguments,types.publics[i].arguments,"complete arguments "+names[i]);}
 const copies=JSON.parse(files["bindings/PRIVATE_LITERAL_COPIES.json"]).private_declarations;
 eq(copies.length,13,"thirteen helper declarations");
 for(const c of copies){const old=P.declaration(donor,c.name,c.kind),selected=P.declaration(src,c.name,c.kind);eq(old.body,c.body,"donor complete declaration "+c.name);eq(selected.body,c.body,"literal selected helper "+c.name);eq(id(c.body),{bytes:c.bytes,computed_git_blob:c.git_blob,sha256:c.sha256},"helper complete identity "+c.name);}
 const clean=P.maskComments(src);
 ok(!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(clean),"no missing proof or custom axiom in selected source");
 eq([...clean.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196Research82.Source35OriginalRowIdentification"],"sole exact selected import");
 eq((clean.match(/^#print axioms /gm)||[]).length,3,"three source axiom commands");
 ok(decls[0].proof.includes("carry a K=0 ∨ carry a K=1"),"raw incoming proof exhausts physical growth bit");
 ok(decls[0].proof.includes("ng_0_0_10")&&decls[0].proof.includes("ng_0_0_13")&&decls[0].proof.includes("ng_0_1_6"),"exact three incoming cell transfers");
 ok(decls[0].proof.includes("nongrowing_zero_fourth_cuts_impossible a K ha hK hc hl3 hh3 h3"),"physical zero fourth contradicted with retained cuts");
 ok(decls[0].proof.includes("growing_ten_thirteen_impossible a K ha hK hc h0 h1"),"growing alternative uses exact first two cells");
 ok(decls[1].proof.includes("actual_predecessor s W r hs hr hW"),"one genuine actual predecessor chosen");
 for(let n=0;n<4;n++)ok(decls[1].proof.includes("hColumns "+n+" (by omega)"),"same predecessor join at index"+n);
 ok(decls[2].proof.includes("refine ⟨hOld,?_⟩")&&decls[2].proof.includes("have hCopy := hOld"),"same entire donor38 retained");
 eq(decls[2].arguments.find(a=>a.name==="ht").type,"110 ≤ t","existing age guard remains explicit");
 ok(decls[2].proof.includes("numeric196_width_bounds (t-17)")&&decls[2].proof.includes("canonical_unique hBound hr"),"width bound concerns the supplied same canonical r");
 ok(decls[2].proof.includes("have hW : 26 ≤ L-1 := by omega"),"width26 derived internally");
 ok(decls[2].proof.includes("have hw : w=0 := by omega")&&decls[2].proof.includes("[10,13,6,0]"),"u1/v0 gives exact forbidden prefix using w<=v");
 ok(decls[2].result.includes("(u=1 → v=1) ∧ u ≤ v"),"only ordered bits added");
 ok(!decls[2].result.includes("u=0"),"no first-bit-zero conclusion silently asserted");
 const graph=JSON.parse(files["DEPENDENCY_MANIFEST.json"]),modules=new Set(graph.nodes.map(n=>n.module));eq(graph.nodes.length,6,"exact six-source closure");
 const pos=new Map(graph.topological_order.map((m,i)=>[m,i]));
 for(const n of graph.nodes){
   const raw=files[n.path];eq(id(raw),{bytes:n.bytes,computed_git_blob:n.git_blob,sha256:n.sha256},"selected dependency identity "+n.module);
   const imports=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);eq(imports,n.imports,"selected imports "+n.module);
   for(const dep of imports)ok(dep==="Std"||(modules.has(dep)&&pos.get(dep)<pos.get(n.module)),"closed ordered dependency "+n.module+" -> "+dep);
 }
 eq(graph.donor_copies.imported,false,"ReturnedFourth source is not an added dependency");
 for(const path of ["audit/Source35RetainedA17OrderedBits.full3.lean","audit/OLD_THIRTY_EIGHT_PROJECTION.full13.lean","audit/ORIGINAL88_INNER_APPLICATION.full13.lean"]){ok(files[path].includes("P196Research82.Source35RetainedA17OrderedBits"),"full audit selected module "+path);ok(!/\b(sorry|admit)\b/.test(P.maskComments(files[path])),"complete audit proof "+path);}
 const author=JSON.parse(E.author_result_raw);eq([author.status,author.members,author.checks,author.failed],["PASS_AUTHOR_SOURCE_CHECKS_ONLY",38,232,0],"already executed author reproduction");
 return {schema:"p196-root179-retained-ordered-bits-independent-v1",status:"PASS_SOURCE_ONLY",checks:checks.length,failed:0,rows:checks,source:"8d757fe9e24e27360cf8715746ef5acfc1a84c02",public_arities:[5,7,13],source_corrections:0,native_executed:false,global_entry:false,claims_u_zero:false,qualification:"Complete source, full types, same-row mathematics, literal private helpers and dependency graph reviewed. Actual Lean compilation and current object custody remain unestablished."};
}
