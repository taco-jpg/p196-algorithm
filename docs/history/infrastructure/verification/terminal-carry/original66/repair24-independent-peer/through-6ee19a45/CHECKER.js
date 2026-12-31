function(x,H){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>{if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));};
 const pin=(s,p)=>same(H.textPin(s),p),lines=(s,re)=>s.match(re)||[];
 const api=JSON.parse(x.author_api.raw),idx=JSON.parse(x.author_index.raw),inv=JSON.parse(x.author_inverse.raw),map=JSON.parse(x.author_map.raw);
 for(const k of ["author_index","author_api","author_inverse","author_map","source_original","source_fresh","original_stdout","actual_edge_definition"])check(k+" full byte identity",pin(x[k].raw,x[k].pin));
 check("API whole fresh source exact",api.full_source===x.source_fresh.raw);
 check("index fresh identity",same(idx.source,x.source_fresh.pin));
 check("index old identity",same(idx.original,x.source_original.pin));
 check("API fresh identity",same(api.repaired,x.source_fresh.pin));
 check("API old identity",same(api.original,x.source_original.pin));
 check("inverse old and fresh identities",same(inv.original,api.original)&&same(inv.repaired,api.repaired));
 check("one old occurrence",x.source_original.raw.split(inv.operation.old).length===2);
 check("one new occurrence",x.source_fresh.raw.split(inv.operation.new).length===2);
 check("whole forward",x.source_original.raw.replace(inv.operation.old,inv.operation.new)===x.source_fresh.raw);
 check("whole backward",x.source_fresh.raw.replace(inv.operation.new,inv.operation.old)===x.source_original.raw);
 check("single intended old line",inv.operation.old==="      by have bound := ports13.2.2.2.2.1 6; omega⟩");
 check("single intended new line",inv.operation.new==="      Nat.lt_succ_of_le (ports13.2.2.2.2.1 6)⟩");
 const ex=eval("("+x.extraction_source+")"),a=ex(x.source_original.raw),b=ex(x.source_fresh.raw);
 check("13 declarations preserved",a.length===13&&b.length===13);
 let changed=0,unchanged=0;
 for(let i=0;i<a.length;i++){
  check("declaration name "+i,a[i].qualified_name===b[i].qualified_name);
  check("full type "+a[i].name,a[i].full_type===b[i].full_type);
  check("stored declaration comparison "+i,same(x.declarations[i],{before:a[i],after:b[i]}));
  if(a[i].name==="profile_both_one_columns"){
   changed++;check("only changed theorem contains exact repair",a[i].full_body!==b[i].full_body&&a[i].full_body.replace(inv.operation.old,inv.operation.new)===b[i].full_body);
  }else{unchanged++;check("other body "+a[i].name,a[i].full_body===b[i].full_body);}
 }
 check("one body and12 other bodies",changed===1&&unchanged===12);
 for(const [key,re]of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["audits",/^#print axioms .+$/gm]]){
  check(key+" unchanged",same(lines(x.source_original.raw,re),lines(x.source_fresh.raw,re)));
 }
 check("three imports",same(lines(x.source_fresh.raw,/^import .+$/gm),api.imports)&&api.imports.length===3);
 check("six audits",same(lines(x.source_fresh.raw,/^#print axioms .+$/gm),api.ordered_audits)&&api.ordered_audits.length===6);
 check("all13 author headers represented",api.complete_declaration_headers.length===13);
 for(const h of api.complete_declaration_headers)check("author header line"+h.line,x.source_fresh.raw.split("\n").slice(h.line-1).join("\n").startsWith(h.head));
 for(const [k,v]of Object.entries(x.original_failure.files))check("original "+k+" exact",pin(v.full_original_bytes_utf8,v.pin));
 check("failure source equals full original",x.original_failure.files["SOURCE.lean.txt"].full_original_bytes_utf8===x.source_original.raw);
 check("original stdout equals separately fetched",x.original_failure.files["STDOUT.txt"].full_original_bytes_utf8===x.original_stdout.raw);
 const receipt=JSON.parse(x.original_failure.files["RECEIPT.json"].full_original_bytes_utf8),consumed=JSON.parse(x.original_failure.files["SOURCE_CONSUMED.json"].full_original_bytes_utf8);
 check("original receipt identity",same(receipt.source,api.original)&&receipt.module===api.module);
 check("original consumed rejection",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0);
 check("original empty stderr",receipt.stderr.bytes===0&&x.original_failure.files["STDERR.txt"].full_original_bytes_utf8==="");
 check("original consumed marker",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&consumed.target.index===24);
 check("executed subject exact",same(consumed.target,x.original_failure.executed_subject));
 check("batch receipt exact",same(x.batch_row,receipt));
 check("original limits unchanged",receipt.limits.timeout_seconds===1200&&receipt.limits.address_space_bytes===6442450944&&receipt.limits.jobs===1);
 check("single measured failure",lines(x.original_stdout.raw,/: error:/g).length===1&&x.original_stdout.raw.startsWith(x.original_failure.executed_subject.relative_source+":249:44: error: omega could not prove the goal:"));
 check("raw and Q atoms explicitly logged",x.original_stdout.raw.includes("o_1 := ↑(highCarryAt (rows.getD (base + 13) [])")&&x.original_stdout.raw.includes("p_1 := ↑(highCarryAt (Q rows base 13)"));
 check("Q remains a reducible abbreviation",x.source_fresh.raw.includes("abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=\n  rows.getD (base+s) []"));
 check("same actual phase13 ports",x.source_fresh.raw.includes("have ports13 := edge_ports width (base+13) _ _\n    (actual_edge width rows hc (base+13) (by omega))"));
 check("N13 value unchanged",x.source_fresh.raw.includes("let N13 : Fin 2 :=\n    ⟨highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6,"));
 check("N13cut remains reflexive",x.source_fresh.raw.includes("have N13cut : N13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6 := rfl"));
 check("new line introduces no escape",!/\bsorry\b|\badmit\b|\baxiom\b|native_decide|set_option/.test(inv.operation.new));
 check("edge_ports exact body pin",pin(x.edge_ports_source.full_source,x.edge_ports_source.source));
 check("edge_ports projected field",x.edge_ports_source.full_source.includes("(∀ i, highCarryAt src (scalarCarry t) i ≤ 1)"));
 check("alias exact body pin",pin(x.actual_edge_alias_source.full_source,x.actual_edge_alias_source.source));
 check("alias ultimate private target",x.actual_edge_alias_source.full_source.includes('elab "p196FiveFourteenEdge" : term => do\n  return Lean.mkConst (Lean.mkPrivateNameCore\n    `P196.W20ScalarT240.Terminal5NineLargeActual\n    `W20ScalarT240.Terminal5NineLarge.actual_edge)'));
 check("actual edge full contract",x.actual_edge_contract.full_type.includes("edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true"));
 check("SDK exact lemma type",x.sdk.declaration==="theorem lt_succ_of_le {n m : Nat} : n ≤ m → n < succ m := succ_le_succ");
 const expectedSources=[x.edge_ports_source.source,x.actual_edge_alias_source.source,x.actual_edge_definition.pin];
 for(let i=0;i<3;i++)check("accepted supporting source "+i,same(x.accepted_binding_authorities[i]?.source,expectedSources[i]));
 check("three direct dependencies qualified",x.direct_import_dispositions.length===3&&x.direct_import_dispositions.every(d=>d.authority?.source||d.batch_row?.status==="PASS"));
 check("two new PASS not prematurely adopted",x.direct_import_dispositions.filter(d=>d.status==="ORIGINAL66_BATCH_PASS_PENDING_ROOT_ADOPTION").length===2);
 check("fresh absent from prior consumption",!x.consumed_ids.includes(api.repaired.git_blob));
 check("author map identities",map.entries.length===map.files.length);
 for(const f of map.files)check("mapped "+f.path,map.entries.some(e=>e.path===f.path&&e.sha===f.git_blob&&e.type==="blob"&&e.mode==="100644"));
 check("no execution",Object.values(x.execution).every(v=>v===0));
 return {schema:"P196_NATIVE66_REPAIR24_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,checks,counts:{headers:13,other_bodies:12,changed_bodies:1,imports:3,audits:6},qualification:"Static whole source/inverse/evidence comparison and bounded proof/caller inspection only."};
}
