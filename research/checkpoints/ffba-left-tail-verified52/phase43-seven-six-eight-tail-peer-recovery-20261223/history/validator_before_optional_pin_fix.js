
function validateClassificationRecovery(authorText, subjectText, H) {
 const author=JSON.parse(authorText),f=author.files,checks=[];
 const check=(id,condition,detail=null)=>checks.push({id,pass:!!condition,detail});
 const compact=s=>s.replace(/\s+/g,"");
 function unwrap(s){s=compact(s);for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i!==s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1);}}
 function splitAnd(s){s=unwrap(s);let p=0,b=0;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;if(s[i]===")")p--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="∧"&&p===0&&b===0)return [s.slice(0,i),s.slice(i+1)];}return null;}
 function project(s,path){for(const bit of path){const a=splitAnd(s);if(!a)throw Error("Projection lacks conjunction: "+s);s=a[bit-1];}return unwrap(s);}
 function result(header){const i=header.lastIndexOf(" :\n");if(i<0)throw Error("Missing result delimiter");return header.slice(i+3).replace(/\s*:=\s*$/,"");}
 const sid=JSON.parse(f["source_identity.json"]),decl=JSON.parse(f["new_declarations.json"]),contracts=JSON.parse(f["project_contracts.json"]),suppliers=JSON.parse(f["supplier_bindings.json"]),std=JSON.parse(f["standard_contracts.json"]),parents=JSON.parse(f["parent_retention.json"]);
 check("author_map_sha256",H.sha256(authorText)==="16290186b73ae69486e98cda4ec38b5ce1416fbec08cbbbbdc048f8f2dd48437");
 check("author_map_git",H.gitBlob(authorText)==="c40dd9350ba9316957baf934844a35238265099a");
 check("author_map_bytes",H.bytesOf(authorText).length===493639);
 check("subject_exact_author",subjectText===f["RootEightPhaseFortyThreeSevenSixEightClassification.lean"]);
 check("subject_sha256",H.sha256(subjectText)===sid.sha256);
 check("subject_bytes",H.bytesOf(subjectText).length===sid.bytes);
 check("subject_git",H.gitBlob(subjectText)===sid.git_blob_computed);
 for(const row of JSON.parse(f["MANIFEST.json"]).files){
  const txt=f[row.path];
  check("manifest_text:"+row.path,typeof txt==="string");
  check("manifest_sha:"+row.path,H.sha256(txt)===row.sha256);
  check("manifest_bytes:"+row.path,H.bytesOf(txt).length===row.bytes);
  check("manifest_git:"+row.path,H.gitBlob(txt)===row.git_blob_computed);
 }
 check("author_file_count",Object.keys(f).length===23);
 check("supplier_count",suppliers.length===11);
 for(const row of suppliers){
  const txt=f[row.path];
  check("supplier:"+row.module,H.sha256(txt)===row.sha256&&H.gitBlob(txt)===row.git_blob_computed&&H.bytesOf(txt).length===row.bytes);
 }
 check("contract_count",contracts.length===16);
 for(const c of contracts){
  check("project_contract:"+c.name,H.sha256(c.contract)===c.contract_sha256&&f[c.supplier.path].includes(c.contract.trimEnd()));
 }
 check("standard_count",std.length===6);
 for(const c of std){
  const full=f[c.full_source_packet_path];
  check("standard_source:"+c.qualified_name,H.sha256(full)===c.source_sha256&&H.gitBlob(full)===c.source_git_blob);
  check("standard_contract:"+c.qualified_name,H.sha256(c.text)===c.sha256&&full.includes(c.text));
 }
 check("theorem_count",decl.theorems.length===4);
 check("definition_count",decl.definitions.length===3);
 check("exact_audit_count",(subjectText.match(/^#print axioms /gm)||[]).length===4);
 check("no_new_macro",!/^macro /m.test(subjectText));
 check("no_sorry_admit_native_decide",!/\b(sorry|admit|native_decide)\b/.test(subjectText));
 for(const d of decl.theorems){
  check("new_header:"+d.name,subjectText.includes(d.header));
  check("new_body:"+d.name,subjectText.includes(d.body.trimEnd()));
 }
 for(const d of decl.definitions)check("new_definition:"+d.name,subjectText.includes(d.definition));
 const contract=name=>contracts.find(x=>x.name===name).contract;
 for(const [child,parent] of [
  ["returning_phase43_seven_six_eight","returning_phase43_seven_seven_sixty_refined"],
  ["returning_phase12_two_second9_seven_six_eight","returning_phase12_two_second9_seven_seven_sixty_refined"]
 ]){
  const h=decl.theorems.find(x=>x.name.endsWith("."+child)).header;
  check("complete_parent:"+child,project(result(h),[1])===unwrap(result(contract(parent))));
  check("universal_second:"+child,project(result(h),[2,1])==="UniversalSevenNoNineTraceQ");
  const p=result(contract(parent));
  check("projection_head7:"+child,project(p,[1,1,1,1,2])==="(Q49).headD0=7");
  check("projection_earlier:"+child,project(p,[1,1,1,2])==="SevenSevenEarlierTraceQ");
  check("projection_sameJ:"+child,project(p,[1,1,2])==="SevenSevenSameJTraceQ");
  check("projection_sixty:"+child,project(p,[2])==="SevenSevenSixtyRefinedQ"&&project(contract("SevenSevenSixtyRefined").split(":=")[1],[2,2])==="ThreeSixtySourceTraceQ");
 }
 const u=decl.definitions.find(x=>x.name==="UniversalSevenNoNineTrace").definition.split(":=")[1];
 check("complete_universal_alias",unwrap(u)===unwrap(result(contract("returning_phase49_seven_nine_exclusion"))));
 const six=contract("SevenSixZeroFollowingTrace").split(":=")[1];
 check("six_actual_reverse_projection",project(six,[2])==="exitCarry(Q49).tail.tail.reverse0=0");
 check("six_refined_projection",project(six,[1,2])==="SevenSixRefinedFactsQ");
 check("six_actual_W_projection",project(contract("SevenSixRefinedFacts").split(":=")[1],[1])==="(Q45).tail.tail.headD0=7");
 const eight=contract("SevenEightOpeningFacts").split(":=")[1];
 check("eight_actual_W_projection",project(eight,[1])==="(Q45).tail.tail.headD0=5");
 check("eight_actual_reverse_projection",project(eight,Array(10).fill(2))==="exitCarry(Q49).tail.tail.reverse0=1");
 check("literal_five_late_rows",compact(contract("ThreeSixtyPhase50Rows")).includes("(z=4∧r=0∧x=8∧j=14∧c=1)∨(z=6∧r=0∧x=12∧j=9∧c=1)∨(z=6∧r=1∧x=13∧j=10∧c=1)∨(z=8∧r=1∧x=17∧j=14∧c=1)∨(z=9∧r=0∧x=18∧j=15∧c=0)"));
 check("phase12_original_hypotheses",subjectText.includes("(P : List Nat) (hrow12 : Q 12=P++[2])")&&subjectText.includes("(h9 : (Q 33).tail.headD 0=9)"));
 return {schema:"p196-classification-tail-cloud-recovery-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Exact text, digest, interface and conjunction projection checks only; no Lean execution or accepted-proof replay."};
}
