
function FnamespaceAt(raw,pos,H){
 const stack=[];
 for(const z of H.maskLean(raw.slice(0,pos)).matchAll(/^\s*(namespace|section|mutual|end)(?:[ \t]+([A-Za-z_][A-Za-z0-9_.']*))?[ \t]*$/gm)){
  if(z[1]==="namespace")stack.push({kind:"namespace",name:z[2]||""});
  else if(z[1]==="section"||z[1]==="mutual")stack.push({kind:z[1],name:""});
  else stack.pop();
 }
 return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
}
function BnamespaceAt(raw,pos,H){const stack=[];for(const z of H.maskLean(raw.slice(0,pos)).matchAll(/^\s*(namespace|section|end)(?:[ \t]+([A-Za-z_][A-Za-z0-9_.']*))?[ \t]*$/gm)){if(z[1]==="namespace")stack.push({kind:"namespace",name:z[2]||""});else if(z[1]==="section")stack.push({kind:"section",name:""});else stack.pop();}return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");}
function Bdeclarations(w,module,H,qualification){
 return H.contractDeclarations(w.raw).map((d,index)=>{
  const namespace=BnamespaceAt(w.raw,d.source_start_utf16,H),kind=(H.maskLean(d.full_declaration).match(/\b(theorem|def|abbrev|structure|inductive|instance|axiom)\b/)||[])[1]||"unknown";
  let full_header=d.full_header;
  if(kind==="theorem"){const end=d.full_declaration.indexOf(" := by");if(end>=0)full_header=d.full_declaration.slice(0,end);}
  const qualified_name=d.name.includes(".")?d.name:(namespace?namespace+".":"")+d.name;
  return {index,module,namespace,name:d.name,qualified_name,kind,private:d.private,visibility:d.private?"private":"public",source:w.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_start_byte:H.utf8(w.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(w.raw.slice(0,d.source_end_utf16)).length,full_header,full_declaration:d.full_declaration,header_identity:H.textPin(full_header),declaration_identity:H.textPin(d.full_declaration),current_qualification:qualification||null};
 });
}
function Bimports(raw){return [...raw.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);}
function Baudits(raw){return [...raw.matchAll(/^#print axioms ([A-Za-z_][A-Za-z0-9_.']*)[ \t]*$/gm)].map(m=>m[1]);}

function Fclone(x){return JSON.parse(JSON.stringify(x));}
function Fowner(I,module){const w=I.sdk_owners.find(x=>x.module===module);if(!w)throw Error("missing SDK owner "+module);return w;}
function FsdkRow(w,name,kind,start,end,header,H,named=true){
 const full=w.raw.slice(start,end), namespace=FnamespaceAt(w.raw,start,H);
 const q=named?(name.includes(".")?name:(namespace?namespace+".":"")+name):null;
 return {module:w.module,namespace,name,qualified_name:q,kind,private:/\bprivate\b/.test(header),visibility:kind==="anonymous_instance"?"EXACT_ANONYMOUS_SDK_INSTANCE":/\bprivate\b/.test(header)?"PRIVATE_SDK_IMPLEMENTATION":"PUBLIC_SDK",source:w.pin,source_start_utf16:start,source_end_utf16:end,source_start_byte:H.utf8(w.raw.slice(0,start)).length,source_end_byte:H.utf8(w.raw.slice(0,end)).length,full_header:header,full_declaration:full,header_identity:H.textPin(header),declaration_identity:H.textPin(full),official_url:w.official_url,lookup:named?"Exact selected Lean v4.19.0 declaration and whole official owner.":"Exact anonymous instance binder and source range; no generated declaration name is assumed."};
}
function FsdkNamed(I,module,name,H){
 const w=Fowner(I,module),matches=H.contractDeclarations(w.raw).filter(d=>d.name===name);
 if(matches.length!==1)throw Error("SDK name not unique "+module+"."+name);
 const d=matches[0];let full=d.full_declaration;
 const extra=full.search(/\n(?:@\[[^\n]*\][ \t]*)?(?:instance|deriving instance|declare_config_elab|builtin_initialize|export)\b/);
 if(extra>=0)full=full.slice(0,extra).trimEnd();
 const kind=(H.maskLean(full).match(/\b(theorem|def|abbrev|structure|inductive|class)\b/)||[])[1]||"declaration";
 return FsdkRow(w,name,kind,d.source_start_utf16,d.source_start_utf16+full.length,d.full_header,H);
}
function FsdkRange(I,module,name,kind,startText,endText,H,named=false){
 const w=Fowner(I,module),start=w.raw.indexOf(startText);
 if(start<0||w.raw.indexOf(startText,start+1)>=0)throw Error("range start not unique "+module+" "+startText);
 const e=w.raw.indexOf(endText,start+startText.length);if(e<0)throw Error("range end missing "+name);
 const full=w.raw.slice(start,e).trimEnd();
 let h=full.indexOf(":=");if(h<0)h=full.search(/\swhere\b/);
 if(h<0)h=full.indexOf("\n  |");if(h<0)h=full.indexOf("\n  /--");if(h<0)h=full.length;
 return FsdkRow(w,name,kind,start,start+full.length,full.slice(0,h).trimEnd(),H,named);
}
function Fsdk(I,H){
 const retained=JSON.parse(I.retained_sdk.raw),rows=Fclone(retained.contracts);
 const selected={
 "Init.Prelude":["Nat.lt_irrefl","decEq","DecidableEq","Nat.decEq","List.hasDecEq","Prod"],
 "Init.Data.Nat.Basic":["sub_zero"],
 "Init.Core":["decidable_of_decidable_of_iff"],
 "Init.Data.List.Basic":["mem_of_elem_eq_true","elem_eq_true_of_mem"],
 "Init.Data.List.Lemmas":["not_mem_nil","mem_cons","mem_cons_self","mem_singleton","mem_singleton_self","forall_mem_cons","forall_mem_nil","mem_nil_iff"],
 "Init.Data.Option.Basic":["toList"],
 "Init.Data.Option.Lemmas":["toList_some","toList_none"],
 "Lean.Elab.Deriving.DecEq":["mkMatch","mkAuxFunction","mkDecEqCmds","mkDecEq","mkDecEqInstance","mkDecEqInstanceHandler"],
 "Lean.Elab.Tactic.Omega.Frontend":["omega","omegaTactic","omegaDefault","evalOmega"],
 "Lean.Elab.Tactic.ElabTerm":["preprocessPropToDecide","blameDecideReductionFailure","evalDecideCore","evalDecide"]
 };
 for(const [m,names]of Object.entries(selected))for(const n of names)rows.push(FsdkNamed(I,m,n,H));
 const ranges=[
 ["Init.Data.List.Basic","Mem","inductive","inductive Mem (a : α) : List α → Prop","\n\ninstance : Membership",true],
 ["Init.Data.List.Basic","anonymous List Membership","anonymous_instance","instance : Membership α (List α) where","\n\ntheorem mem_of_elem",false],
 ["Init.Data.List.Basic","anonymous decidable List membership","anonymous_instance","instance [BEq α] [LawfulBEq α] (a : α) (as : List α) : Decidable (a ∈ as) :=","\n\ntheorem mem_append_left",false],
 ["Init.Data.List.Basic","decidableBAll","instance","instance decidableBAll (p : α → Prop) [DecidablePred p] :","\n\n/-! ## Sublists",true],
 ["Init.Prelude","anonymous BEq from DecidableEq","anonymous_instance","instance [DecidableEq α] : BEq α where","\n\n\n/--",false],
 ["Init.Prelude","anonymous Decidable And","anonymous_instance","@[macro_inline] instance {p q} [dp : Decidable p] [dq : Decidable q] : Decidable (And p q) :=","\n\n@[macro_inline] instance [dp",false],
 ["Init.Prelude","anonymous Decidable Or","anonymous_instance","@[macro_inline] instance [dp : Decidable p] [dq : Decidable q] : Decidable (Or p q) :=","\n\ninstance [dp : Decidable p] : Decidable (Not p)",false],
 ["Init.Prelude","anonymous Decidable Not","anonymous_instance","instance [dp : Decidable p] : Decidable (Not p) :=","\n\n/-! # Boolean",false],
 ["Init.Prelude","anonymous Nat DecidableEq","anonymous_instance","@[inline] instance : DecidableEq Nat := Nat.decEq","\n\nset_option",false],
 ["Init.Prelude","Nat.decLe","instance","@[extern \"lean_nat_dec_le\"]\ninstance Nat.decLe","\n\n/--",true],
 ["Init.Prelude","Nat.decLt","instance","@[extern \"lean_nat_dec_lt\"]\ninstance Nat.decLt","\n\ninstance : Min",true],
 ["Init.Prelude","anonymous List DecidableEq","anonymous_instance","instance {α : Type u} [DecidableEq α] : DecidableEq (List α) := List.hasDecEq","\n\n/--",false],
 ["Init.Core","LawfulBEq","class","class LawfulBEq (α : Type u) [BEq α] : Prop where","\n\nexport LawfulBEq",true],
 ["Init.Core","anonymous LawfulBEq from DecidableEq","anonymous_instance","instance [DecidableEq α] : LawfulBEq α where","\n\ninstance : LawfulBEq Char",false],
 ["Init.Core","anonymous product DecidableEq","anonymous_instance","instance [DecidableEq α] [DecidableEq β] : DecidableEq (α × β) :=","\n\ninstance [BEq α]",false],
 ["Init.Core","anonymous Decidable implication","anonymous_instance","@[macro_inline] instance {p q} [Decidable p] [Decidable q] : Decidable (p → q) :=","\n\ninstance {p q}",false],
 ["Init.Core","anonymous Decidable iff","anonymous_instance","instance {p q} [Decidable p] [Decidable q] : Decidable (p ↔ q) :=","\n\n/-! # if-then",false]
 ];
 for(const [m,n,k,s,e,named]of ranges)rows.push(FsdkRange(I,m,n,k,s,e,H,named));
 for(let i=retained.contracts.length;i<rows.length;i++)rows[i].index=i;
 const dec=rows.find(x=>x.qualified_name==="Lean.Elab.Deriving.DecEq.mkDecEqInstanceHandler");
 const own=Bdeclarations(I.subjects[0].source,I.subjects[0].module,H);
 const generated=Fclone(retained.generated_declaration_bindings);
 for(const n of ["Cell","Port"]){const d=own.find(x=>x.name===n);generated.push({kind:"OWN_STRUCTURE_DERIVING_DECIDABLE_EQ",subject:I.subjects[0].module,structure:n,private:d.private,source:d.source,complete_structure:d.full_declaration,structure_identity:d.declaration_identity,exact_directive:"deriving DecidableEq",official_handler:dec.qualified_name,official_handler_contract_index:dec.index,official_handler_source:dec.source,qualification:"Symbolic deriving declaration and official generator are retained; no expanded generated instance proof or native evidence is claimed."});}
 for(const [q,o]of [["List.Mem.head","List.Mem"],["List.Mem.tail","List.Mem"]]){const d=rows.find(x=>x.qualified_name===o);generated.push({kind:"GENERATED_CONSTRUCTOR",name:q,owner:o,owner_contract_index:d.index,source:d.source,full_owner:d.full_declaration});}
 return {schema:"FOUR_CLOCK_COMPLETE_SELECTED_SDK_V1",release:"Lean v4.19.0",status:"SOURCE_CONTRACTS_COMPLETE_PENDING_NATIVE",retained_arithmetic_sdk:I.retained_sdk.pin,retained_contract_count:retained.contracts.length,contracts:rows,whole_sources:I.sdk_owners.map(w=>({module:w.module,source:w.pin,official_url:w.official_url,full_source_utf8:w.raw})),generated_declaration_bindings:generated,decide_resolution:{retained_partial_packet:I.partial_sdk.pin,correct_official_owner:Fowner(I,"Lean.Elab.Tactic.ElabTerm").pin,actual_path:"src/Lean/Elab/Tactic/ElabTerm.lean",ordinary_subject_syntax:"by decide",native_decide_occurrences_in_subjects:0,scope:"The finite certificate and all elementary by-decide proofs remain ordinary Lean source. This packet records complete selected tactic/instance contracts without executing reduction, a graph search, or a compiler."},counts:{contracts:rows.length,whole_sdk_owners:I.sdk_owners.length,generated_bindings:generated.length},scope:"Retains all 49 previous arithmetic rows literally, and adds the selected List/Option membership, finite decidability, deriving, ordinary decide and omega defining contracts needed by these sources. Whole official owners are preserved. This is an exact selected SDK contract set, not a claim to enumerate every transitive Lean elaborator dependency.",execution:{Lean:0,compiler:0,native:0,graph_enumeration:0,finite_grid:0}};
}


function Fexamples(w,H){
 const starts=[...H.maskLean(w.raw).matchAll(/^example\b/gm)].map(m=>m.index),out=[];
 for(let i=0;i<starts.length;i++){
  const start=starts[i],limit=starts[i+1]??w.raw.length;let end=limit;
  const audit=H.maskLean(w.raw.slice(start,limit)).search(/^#(?:print|check)\b/m);if(audit>=0)end=start+audit;
  const full=w.raw.slice(start,end).trimEnd(),eq=full.indexOf(":=");if(eq<0)throw Error("example missing proof");
  const header=full.slice(0,eq).trimEnd(),body=full.slice(eq+2).trim();
  out.push({index:i,source:w.pin,start_utf16:start,end_utf16:start+full.length,start_byte:H.utf8(w.raw.slice(0,start)).length,end_byte:H.utf8(w.raw.slice(0,start+full.length)).length,full_header:header,full_example:full,body,header_identity:H.textPin(header),example_identity:H.textPin(full)});
 }
 return out;
}
function Fnormal(s){return s.replace(/\s+/g," ").trim();}
function Faudits(s,H){
 const source=[...H.maskLean(s.source.raw).matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z0-9_.']*)/gm)].map(m=>m[1]);
 const driver=[...H.maskLean(s.driver.raw).matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z0-9_.']*)/gm)].map(m=>m[1]);
 return {source,qualified_source:source.map(n=>n.includes(".")?n:s.module+"."+n),driver};
}
function Ftypes(s,H){
 const declarations=Bdeclarations(s.source,s.module,H),examples=Fexamples(s.driver,H),audits=Faudits(s,H);
 const expected=s.index===0?["Cell","cell","physical_four_columns"]:s.index===1?["original_four_growth_last_no_outer_return","packed_outer_digits_return"]:["scalar_four_growth_last_impossible","scalar_legal_four_return_impossible"];
 if(examples.length!==expected.length)throw Error("wrong example count");
 const rows=examples.map((e,index)=>{
  const name=expected[index],d=declarations.find(x=>x.name===name);
  if(!d||d.private)throw Error("missing public declaration "+name);
  let t,headerMatches,scope;
  if(name==="Cell"){t="Type";headerMatches=e.full_header==="example : Type"&&e.body==="Cell"&&d.kind==="structure";scope="SUPPORT_STRUCTURE_TYPE_EXAMPLE";}
  else if(name==="cell"){t="Nat → Nat → Nat → Nat → Cell";headerMatches=e.full_header==="example : "+t&&e.body==="cell"&&d.full_header==="def cell (a b l h : Nat) : Cell";scope="SUPPORT_FUNCTION_TYPE_EXAMPLE";}
  else{
   const tail=d.full_header.replace(new RegExp("^theorem\\s+"+name+"\\b"),"").trim();
   headerMatches=Fnormal(e.full_header.replace(/^example\b/,""))===Fnormal(tail);
   t=H.typeFromHeader(d.full_header);scope="COMPLETE_THEOREM_TYPE_EXAMPLE";
  }
  if(!headerMatches)throw Error("complete type mismatch "+name);
  return {index,name,qualified_name:d.qualified_name,kind:scope,source:s.source.pin,complete_source_type:d.full_header,declaration_quantified_type:t,complete_imported_type:t,complete_imported_header:e.full_header,complete_imported_example:e.full_example,driver_presentation:scope==="COMPLETE_THEOREM_TYPE_EXAMPLE"?"Complete bound example matches the whole theorem header modulo whitespace.":scope==="SUPPORT_STRUCTURE_TYPE_EXAMPLE"?"Exact structure-as-Type example; the complete structure declaration is retained separately.":"Exact binder-to-arrow presentation of def cell (a b l h : Nat) : Cell.",source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_start_utf16+d.full_header.length,source_start_byte:d.source_start_byte,source_end_byte:d.source_start_byte+H.utf8(d.full_header).length,driver_start_utf16:e.start_utf16,driver_end_utf16:e.end_utf16,driver_start_byte:e.start_byte,driver_end_byte:e.end_byte,source_type_identity:H.textPin(d.full_header),type_identity:H.textPin(t),example_identity:e.example_identity,source_axiom_audit:scope==="COMPLETE_THEOREM_TYPE_EXAMPLE"?"#print axioms "+name:null,fully_qualified_axiom_audit:scope==="COMPLETE_THEOREM_TYPE_EXAMPLE"?"#print axioms "+d.qualified_name:null};
 });
 return {schema:"FOUR_CLOCK_COMPLETE_PUBLIC_TYPES_V1",subject:{module:s.module,source:s.source.pin,driver:s.driver.pin},types:rows,source_audits:audits.source,qualified_source_audits:audits.qualified_source,driver_audits:audits.driver,counts:{full_public_types:rows.length,theorem_types:rows.filter(x=>x.kind==="COMPLETE_THEOREM_TYPE_EXAMPLE").length,support_examples:rows.filter(x=>x.kind!=="COMPLETE_THEOREM_TYPE_EXAMPLE").length,ordered_audits:audits.driver.length},scope:"The two FourColumn support examples are preserved independently of its one theorem audit. Type-example and audit counts are intentionally separate; no audit or theorem has been added."};
}
function FsourceByModule(I,module){const w=I.source_pool.find(x=>x.module===module);if(!w)throw Error("missing project source "+module);return w;}
const FproviderCache=new Map();
function Fqualified(I,w){
 let ps=FproviderCache.get(I.authority.providers.pin.git_blob);if(!ps){ps=JSON.parse(I.authority.providers.raw).providers;FproviderCache.set(I.authority.providers.pin.git_blob,ps);}
 const j=ps.findIndex(p=>p.module===w.module&&p.source.git_blob===w.pin.git_blob);
 if(j<0)return null;
 return {status:"ACTUAL229_QUALIFIED_EXACT_SOURCE_OBJECT",provider_index:j,providers:I.authority.providers.pin,provider_row:Fclone(ps[j]),source:w.pin,object:ps[j].object,imports:ps[j].imports};
}
const FprojectDeclarationCache=new Map();
function Fcontract(I,module,name,H,use){
 const w=FsourceByModule(I,module);
 let rows=FprojectDeclarationCache.get(w.pin.git_blob);
 if(!rows){rows=H.contractDeclarations(w.raw);FprojectDeclarationCache.set(w.pin.git_blob,rows);}
 const possible=rows.filter(d=>d.name===name||d.name===name.split(".").pop());
 const found=possible.map(d=>({d,namespace:FnamespaceAt(w.raw,d.source_start_utf16,H)})).find(x=>(x.d.name.includes(".")?x.d.name:(x.namespace?x.namespace+".":"")+x.d.name)===name||(!name.includes(".")&&x.d.name===name));
 if(!found)throw Error("project contract missing "+module+"."+name);
 const {d,namespace}=found,kind=(H.maskLean(d.full_declaration).match(/\b(theorem|def|abbrev|structure|inductive|instance|axiom)\b/)||[])[1]||"unknown";
 let full_header=d.full_header;if(kind==="theorem"){const end=d.full_declaration.indexOf(" := by");if(end>=0)full_header=d.full_declaration.slice(0,end);}
 return {module,namespace,name:d.name,qualified_name:d.name.includes(".")?d.name:(namespace?namespace+".":"")+d.name,kind,private:d.private,visibility:d.private?"private":"public",source:w.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_start_byte:H.utf8(w.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(w.raw.slice(0,d.source_end_utf16)).length,full_header,full_declaration:d.full_declaration,header_identity:H.textPin(full_header),declaration_identity:H.textPin(d.full_declaration),current_qualification:Fqualified(I,w),pending_supplier_binding:Fqualified(I,w)?null:(I.parent_bindings[module]||null),use_kind:use||"DIRECT_PUBLIC_REFERENCE",private_name_not_imported:d.private?true:undefined};
}
function Fcontracts(I,H){
 const idx=I.index,rows=[],foundation="P196.Foundations.LychrelDigitSums",column="P196.OriginalMotifScalarFourColumn",physical="P196.OriginalMotifScalarFourPhysical",lift="P196.OriginalMotifScalarBoundaryLift",budget="P196.OriginalMotifScalarBoundaryReturnBudget";
 const push=(m,n,use)=>rows.push(Fcontract(I,m,n,H,use));
 if(idx===1){
  for(const r of JSON.parse(I.foundation_contracts.raw).contracts)push(r.module,r.qualified_name);
  push(foundation,"Lychrel196.step");for(const n of ["Cell","cell","physical_four_columns"])push(column,n);
  push(lift,"scalarPackedDigits");push(lift,"glued","DEFINITIONAL_REDUCTION_THROUGH_PUBLIC_scalarPackedDigits");push(lift,"bd","DEFINITIONAL_REDUCTION_THROUGH_PUBLIC_scalarPackedDigits");
 }
 if(idx===2){
  push(foundation,"DecimalDigits.Canonical");push(foundation,"Lychrel196.step");
  for(const n of ["scalarPacked","scalarPackedDigits","LegalScalarBoundary","scalar_packed_canonical","scalar_packed_step","grownMiddle"])push(lift,n);
  for(const n of ["original_four_growth_last_no_outer_return","packed_outer_digits_return"])push(physical,n);
  push(budget,"scalar_legal_short_return_budget");
 }
 rows.forEach((r,index)=>r.contract_index=index);const ownerModules=[...new Set(rows.map(x=>x.module))];
 return {schema:"FOUR_CLOCK_COMPLETE_DEFINING_CONTRACTS_V1",subject:{module:I.subjects[idx].module,source:I.subjects[idx].source.pin},contracts:rows,whole_sources:ownerModules.map(m=>{const w=FsourceByModule(I,m);return {module:m,source:w.pin,full_source_utf8:w.raw,qualification:Fqualified(I,w)}}),retained_foundation_contracts:I.foundation_contracts.pin,counts:{contracts:rows.length,whole_project_owners:ownerModules.length,direct_public_references:rows.filter(x=>!x.private).length,private_definitional_bodies:rows.filter(x=>x.private).length,literal_private_donors:0},scope:"Selected used public contracts and the two private definitional bodies reached through scalarPackedDigits are recorded. No private name is imported and no donor proof is copied. FourColumn uses only the standard library despite importing the qualified Foundation."};
}
function Fclosure(I,H){
 const subject=I.subjects[I.index],nodes=[],edges=[],standard=[],seen=new Set(),visiting=new Set();
 function visit(module){
  if(seen.has(module))return;if(visiting.has(module))throw Error("project import cycle");visiting.add(module);
  const w=FsourceByModule(I,module),imports=Bimports(w.raw);
  for(const m of imports){if(m.startsWith("P196.")){visit(m);edges.push({from:module,to:m});}else standard.push({from:module,to:m,status:"LEAN_4_19_STDLIB"});}
  const q=Fqualified(I,w),own=module===subject.module,pending=I.parent_bindings[module]||null;
  if(!own&&!q&&!pending)throw Error("unbound pending parent "+module);
  nodes.push({index:nodes.length,module,source:w.pin,full_source_utf8:w.raw,imports,status:own?"OWN_SOURCE_ONLY_UNCOMPILED":q?"ACTUAL229_QUALIFIED_EXACT_SOURCE_OBJECT":"REVIEWED_PENDING_SOURCE_AND_IMPORTED_TYPE_NATIVE",qualification:own?null:q||pending,object:q?q.object:null});
  visiting.delete(module);seen.add(module);
 }
 visit(subject.module);
 return {schema:"FOUR_CLOCK_TRANSITIVE_SOURCE_CLOSURE_V1",subject:{module:subject.module,source:subject.source.pin,driver:subject.driver.pin},root:subject.module,current_authority:Object.fromEntries(Object.entries(I.authority).map(([k,w])=>[k,w.pin])),nodes,edges,standard_edges:standard,topological_order:nodes.map(x=>x.module),reviewed_pending_parents:nodes.filter(x=>x.status==="REVIEWED_PENDING_SOURCE_AND_IMPORTED_TYPE_NATIVE").map(x=>({module:x.module,...x.qualification})),counts:{nodes:nodes.length,qualified:nodes.filter(x=>x.status==="ACTUAL229_QUALIFIED_EXACT_SOURCE_OBJECT").length,pending:nodes.filter(x=>x.status==="REVIEWED_PENDING_SOURCE_AND_IMPORTED_TYPE_NATIVE").length,own:1,project_edges:edges.length,standard_edges:standard.length},scope:"Complete current229 source import cone. Qualified provider rows retain original qualification scopes and objects literally. All pending sources remain uncompiled; no graph, profile, or period result is re-proved here.",execution:{source_compiler_invocations:0,imported_driver_invocations:0,native:0,original_endpoints:0,ref_mutations:0}};
}
function Fbuild(I,H){
 const s=I.subjects[I.index],ds=Bdeclarations(s.source,s.module,H,{status:"OWN_SOURCE_ONLY_UNCOMPILED"});
 return {declarations:{schema:"FOUR_CLOCK_COMPLETE_DECLARATIONS_V1",subject:{module:s.module,source:s.source.pin},declarations:ds,counts:{declarations:ds.length,private:ds.filter(x=>x.private).length,public:ds.filter(x=>!x.private).length},source_unchanged:true},types:Ftypes(s,H),contracts:Fcontracts(I,H),closure:Fclosure(I,H)};
}

function Fhistory(I,contracts,H){
 const rows=[];
 for(const old of I.historical_parent_sources){
  const now=FsourceByModule(I,old.module),selected=contracts.contracts.filter(x=>x.module===old.module);
  const previousI={...I,source_pool:I.source_pool.map(w=>w.module===old.module?old:w)};
  for(const current of selected){
   const before=Fcontract(previousI,old.module,current.qualified_name,H,current.use_kind);
   rows.push({module:old.module,name:current.name,qualified_name:current.qualified_name,before_source:old.pin,current_source:now.pin,before_full_header:before.full_header,current_full_header:current.full_header,full_header_literal:before.full_header===current.full_header,before_whole_declaration:before.full_declaration,current_whole_declaration:current.full_declaration,used_body_literal:before.full_declaration===current.full_declaration,before_header_identity:before.header_identity,current_header_identity:current.header_identity,before_declaration_identity:before.declaration_identity,current_declaration_identity:current.declaration_identity,current_source_start_utf16:current.source_start_utf16,current_source_end_utf16:current.source_end_utf16,current_source_start_byte:current.source_start_byte,current_source_end_byte:current.source_end_byte,current_qualification:current.current_qualification,pending_supplier_binding:current.pending_supplier_binding});
  }
 }
 return {schema:"FOUR_CLOCK_HISTORICAL_PARENT_BINDING_V1",subject:I.subjects[I.index].module,original_packet:I.original_packet.pin,original_authority:JSON.parse(I.original_packet.raw).current_authority,current_authority:Object.fromEntries(Object.entries(I.authority).map(([k,w])=>[k,w.pin])),historical_source_only_parent_rows:JSON.parse(I.original_packet.raw).source_only_parents,rows,source_and_driver_unchanged:true,scope:"Historical source-only Lift and ReturnBudget selectors are retained. Selected used headers and whole bodies are compared to the exact current sources; current Lift is qualified by actual229, current ReturnBudget remains pending. No subject source or public statement is changed."};
}

function Fqualification(I,closure,H){
 const s=I.subjects[I.index];
 return {schema:"FOUR_CLOCK_ACTUAL229_QUALIFICATION_V1",status:"CURRENT229_IMPORTS_BOUND_OWN_NATIVE_PENDING",subject:{module:s.module,source:s.source.pin,driver:s.driver.pin},authority:closure.current_authority,qualified:closure.nodes.filter(n=>n.status==="ACTUAL229_QUALIFIED_EXACT_SOURCE_OBJECT").map(n=>({module:n.module,source:n.source,object:n.object,imports:n.imports,...n.qualification})),pending:closure.reviewed_pending_parents,body_review:I.body_peer.pin,full_API_review:null,full_API_review_status:"PENDING_DISTINCT_API_REVIEW",counts:{qualified:closure.counts.qualified,pending:closure.counts.pending,own:1},own_source_native:false,scope:"Binds unchanged exact source import owners to the ratified actual229 registry. Retained bounded source/type review is not a compiler or full-API review. Current pending parent snapshots remain literal."};
}
