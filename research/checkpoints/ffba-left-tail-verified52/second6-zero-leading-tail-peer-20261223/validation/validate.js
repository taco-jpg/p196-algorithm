function validateCap24Review(I,H) {
 const checks=[]; const check=(id,ok,detail)=>checks.push({id,pass:!!ok,detail:detail??null});
 const norm=s=>s.replace(/\s+/g," ").trim();
 function imports(s){return [...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);}
 function strip(s){s=s.trim();while(s[0]==="("){let d=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0){last=i;break;}}if(last===s.length-1)s=s.slice(1,-1).trim();else break;}return s;}
 function conjunction(s){s=strip(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return{left:s.slice(0,i).trim(),right:s.slice(i+1).trim()};}return null;}
 const definitions={};for(const c of I.contracts){if(c.kind==="def"||c.kind==="abbrev")definitions[c.name]=c.contract.slice(c.contract.indexOf(":=")+2).trim();}
 for(const d of I.declarations){if(d.kind==="def"||d.kind==="abbrev")definitions[d.name]=d.text.slice(d.text.indexOf(":=")+2).trim();}
 function project(s,path){for(const bit of path.split(".")){let t=conjunction(s);if(!t){const m=strip(s).match(/^([A-Za-z0-9_]+) Q$/);if(!m||!definitions[m[1]])throw new Error("Cannot project "+path+" through "+s);s=definitions[m[1]];t=conjunction(s);}if(!t)throw new Error("No conjunction");s=bit==="1"?t.left:t.right;}return strip(s);}
 function ret(s){const n=s.lastIndexOf(" :\n");if(n<0)throw new Error("Missing return boundary");return s.slice(n+3).trim();}
 function fields(s){s=strip(s);const a=conjunction(s);return a?[...fields(a.left),...fields(a.right)]:[s];}
 function existsBody(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===","&&d===0)return s.slice(i+1).trim();}throw new Error("No existential comma");}
 const cby=Object.fromEntries(I.contracts.map(c=>[c.name,c])),dby=Object.fromEntries(I.declarations.map(d=>[d.name,d]));
 check("source.sha256",H.sha256(I.source)==="24cbd2175cc0574176df1ca46bc4884a1356e350e3fee506768682e8bfd98fe6");
 check("source.bytes",H.bytesOf(I.source).length===30085);
 check("source.git",H.gitBlob(I.source)==="39479913d6051f4dcba84625686819e0b23b7155");
 check("source.local_equals_remote",I.source===I.author.files["RootEightPhaseFortyThreeSevenSixZeroLeading.lean"]);
 check("source.direct_imports",JSON.stringify(imports(I.source))===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero","Lean.PrivateName"]));
 check("source.no_admissions_or_execution",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|run_elab)\b|#eval|#compile/.test(I.source));
 check("source.body_count",I.declarations.filter(d=>d.kind==="theorem").length===15);
 check("source.definition_count",I.declarations.filter(d=>d.kind!=="theorem").length===6);
 const publicNames=I.declarations.filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>d.name);
 const auditNames=[...I.source.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
 check("source.audit_exact_public_list",JSON.stringify(publicNames)===JSON.stringify(auditNames)&&auditNames.length===9);
 for(const d of I.declarations){
   const old=I.authorDeclarations.find(x=>x.name===d.name);
   check("decl."+d.name+".header",old&&old.header===d.header);
   check("decl."+d.name+".whole_body_pin",old&&old.bytes===d.bytes&&old.sha256===d.sha256&&old.computed_git===d.git);
   check("decl."+d.name+".source_span",I.source.includes(d.text));
 }
 for(const c of I.contracts){
   const p=I.projects[c.module];const b=I.suppliers.find(b=>b.module===c.module);
   check("api."+c.module+"."+c.name+".exact",!!p&&p.text.includes(c.contract));
   check("api."+c.module+"."+c.name+".contract_hash",H.sha256(c.contract)===c.contract_sha256);
   check("api."+c.module+"."+c.name+".source_pin",!!p&&H.sha256(p.text)===c.source_sha256&&H.gitBlob(p.text)===c.source_git_blob&&b?.sha256===c.source_sha256);
 }
 for(const b of I.suppliers){
   const p=I.projects[b.module],pin=b.git_blob??b.git_blob_computed;
   check("supplier."+b.module+".full_bytes",!!p&&H.bytesOf(p.text).length===b.bytes&&H.sha256(p.text)===b.sha256&&H.gitBlob(p.text)===pin);
   const actual=I.core.pairs.find(p=>p.module===b.module);
   check("supplier."+b.module+".current627_status",b.current627_tuple?JSON.stringify(actual)===JSON.stringify(b.current627_tuple):actual===undefined);
   const actualImports=imports(p.text);
   check("supplier."+b.module+".import_list",JSON.stringify(actualImports)===JSON.stringify(I.importReuse.full_source_imports[b.module]));
 }
 check("core.count",I.core.accepted_count===627&&I.core.pairs.length===627);
 check("core.sha256",H.sha256(I.coreText)==="acec0d9ccfe133b9ed33e03aaf939a7deb3dc392b9c9379c54d4ee656e572e3f");
 check("core.accepted_supplier_count",I.suppliers.filter(b=>b.current627_tuple).length===12);
 check("core.pending_supplier_count",I.suppliers.filter(b=>!b.current627_tuple).length===11);
 for(const b of I.standardBindings){
   const p=I.standards[b.path];
   check("standard.source."+b.path,!!p&&H.sha256(p.text)===b.sha256&&H.bytesOf(p.text).length===b.bytes&&H.gitBlob(p.text)===b.computed_git);
 }
 for(const c of I.standardContracts){
   const p=I.standards[c.full_source_path];
   check("standard.api."+c.qualified_name+".exact",!!p&&p.text.includes(c.text));
   check("standard.api."+c.qualified_name+".hash",H.sha256(c.text)===c.sha256&&H.bytesOf(c.text).length===c.bytes&&H.gitBlob(c.text)===c.computed_git);
   check("standard.api."+c.qualified_name+".source",!!p&&p.sha256===c.full_source_sha256&&p.computed_git===c.full_source_git_computed);
 }
 for(const c of I.standardSupplement){
   check("standard.supplement."+c.name,I.standards[c.path].text.includes(c.text)&&H.sha256(c.text)===c.sha256&&I.standards[c.path].sha256===c.full_source_sha256);
 }
 check("standard.generated_cons",I.standards["standard/Init/Prelude.lean"].text.includes(I.generatedCons.inductive_declaration)&&H.sha256(I.generatedCons.inductive_declaration)===I.generatedCons.sha256);
 for(const a of I.aliases){
   const decl=a.new_in_subject?I.source:I.projects[a.declaring_module].text;
   const target=I.projects[a.target_module];
   check("alias."+a.name+".literal",decl.includes(a.macro)&&H.sha256(a.macro)===a.sha256&&H.bytesOf(a.macro).length===a.bytes);
   check("alias."+a.name+".target",!!target&&target.text.includes(a.target_contract)&&H.sha256(target.text)===a.target_source_sha256&&H.gitBlob(target.text)===a.target_source_git);
   check("alias."+a.name+".pure_identifier",a.macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&!/(?:run_tac|run_elab|elab|unsafe)/.test(a.macro));
 }
 const projectionChecks=[
  ["hZero","SevenSixZeroFollowingTrace Q","1.1.1","SevenSevenEarlierTrace Q"],
  ["hZero","SevenSixZeroFollowingTrace Q","1.1.2.2","SevenEvenOpeningTrace Q"],
  ["hZero","SevenSixZeroFollowingTrace Q","1.2","SevenSixRefinedFacts Q"],
  ["hZero","SevenSixZeroFollowingTrace Q","2","exitCarry (Q 49).tail.tail.reverse 0=0"]
 ];
 for(const [v,t,p,e]of projectionChecks)check("projection."+v+"."+p,norm(project(t,p))===norm(e),{actual:project(t,p),expected:e});
 for(const [child,parent]of [["returning_phase43_seven_six_zero_leading","returning_phase43_seven_six_reverse_zero"],["returning_phase12_two_second9_seven_six_zero_leading","returning_phase12_two_second9_seven_six_reverse_zero"]]){
   const ch=dby[child].header,pa=cby[parent].contract,ct=ret(ch),pt=ret(pa),split=conjunction(ct);
   check("parent."+child+".literal_first_conjunct",!!split&&norm(strip(split.left))===norm(strip(pt)));
   check("parent."+child+".all_hypotheses",norm(ch.slice(0,ch.lastIndexOf(" :\n")).replace(child,parent))===norm(pa.slice(0,pa.lastIndexOf(" :\n"))));
   for(const [p,e]of [["2","SevenSixZeroFollowingTrace Q"],["1.1.1.2","SevenSevenSameJTrace Q"],["1.2.2.2","ThreeSixtySourceTrace Q"]])
     check("parent."+child+".projection."+p,norm(project(pt,p))===norm(e));
   check("parent."+child+".whole_constructor",dby[child].text.includes("exact ⟨hkeep,hnew.2.2.2⟩"));
 }
 const layouts=[];
 for(const [variable,def,witnesses]of [["hEven","SevenEvenOpeningTrace",12],["hSame","SevenSevenSameJTrace",6],["hSixty","ThreeSixtySourceTrace",14],["hEarlier","SevenSevenEarlierTrace",7]]){
   const found=I.source.match(new RegExp("obtain\\s+⟨([^⟩]*)⟩\\s*:=\\s*"+variable+"\\b"));
   const names=found?found[1].split(",").map(s=>s.trim()):[];
   const fs=fields(existsBody(definitions[def]));
   check("layout."+variable+".field_count",names.length===witnesses+fs.length,{names:names.length,witnesses,fields:fs.length});
   layouts.push({variable,definition:def,witnesses:names.slice(0,witnesses),fields:fs.map((type,i)=>({variable:names[witnesses+i],type}))});
 }
 const generic=fields(ret(dby.seven_six_zero_leading_sources.header));
 check("parent.raw.full_three_records",JSON.stringify(generic.map(norm))===JSON.stringify(["SevenSixZeroFollowingTrace Q","SevenSevenSameJTrace Q","ThreeSixtySourceTrace Q","SevenSixZeroLeadingTrace Q"].map(norm)));
 check("parent.raw.literal_constructor",dby.seven_six_zero_leading_sources.text.includes("exact ⟨hZeroKeep,hSameKeep,hSixtyKeep,hnew⟩"));
 for(const [id,t]of [
  ["actual_R_join","(List.cons.inj (List.cons.inj (h49s.symm.trans hQ49)).2).2"],
  ["actual_R60_join","(List.cons.inj (List.cons.inj (h49c.symm.trans hQ49)).2).2"],
  ["actual_J_join","(List.cons.inj (h51c.symm.trans h51s)).2"],
  ["actual_Y_join","(List.cons.inj (h52c.symm.trans h52s)).2"],
  ["actual_S_join","(List.cons.inj (h53c.symm.trans h53s)).2"],
  ["actual_W_join","(List.cons.inj (List.cons.inj (h45old.symm.trans hQ45)).2).2"],
  ["true_F_inlet","have hFdef : F=aligned U 0 1"],
  ["full_50_terminal","sixZeroPhase50Inner E=U++[16]"],
  ["full_52_terminal","(9::(digits F.reverse 1).reverse)=T++[10]"],
  ["U_nonempty_by_length","simpa only [hn,List.length_nil] using hEU"],
  ["T_nonempty_by_length","simpa only [hn,List.length_nil] using hFT"]
 ])check("source.semantic_anchor."+id,I.source.includes(t));
 const Ipath=I.importReuse.path_to_accepted625;
 for(let i=0;i<Ipath.length-1;i++)check("imports.path625."+i,imports(I.projects[Ipath[i]].text).includes(Ipath[i+1]));
 for(const r of I.localAuthorReadback.files){
   const t=I.author.files[r.path];
   check("author."+r.path+".complete_local_remote",r.exact_text&&H.bytesOf(t).length===r.bytes&&H.sha256(t)===r.sha256&&H.gitBlob(t)===r.git);
 }
 check("author.map_pin",H.sha256(I.authorMapText)==="865986e2ed3959dc168e2c122cea64b32adcd3a6929e39b623ecf8db9dbe6fd5"&&H.gitBlob(I.authorMapText)==="731a4354e3e8787c354e50afb1716f81b957109d");
 check("author.actual_commit",I.commit.sha==="1bad586a175d33073c6d9c4bd2fd2337b271c2f6"&&I.commit.parents.length===1&&I.commit.parents[0].sha==="992193b939f3ed9b1b66b27c00dddc0e6444b77b"&&I.commit.commit.tree.sha==="50f25a8ba54f21f25e1c7e94b2af4498d4b65cdd");
 for(const b of I.publication.actual_files){const a=I.commit.files.find(f=>f.filename===b.path);check("author.commit_path."+b.path,!!a&&a.status==="added"&&a.sha===b.actual_git);}
 check("author.only_five_added_paths",I.commit.files.length===5&&I.commit.files.every(f=>f.status==="added"&&f.filename.startsWith(I.publication.prefix+"/")));
 check("history.old_source_not_claimed",!I.publication.historical_source.exact_bytes_available&&!I.publication.historical_source.equivalence_claim&&!I.publication.historical_source.difference_explained);
 check("peer.bed8_pin",H.sha256(I.bed8PeerText)==="aeca3ed76ff30799d946c6ea883b44672e05f8cd28343e39052b9e2b5f6ee69a");
 check("peer.even_independent_root_pin",H.sha256(I.evenPeerText)==="53bc0921f5ff6fcda00b81fa3a22aa0e9bec7777fc7579b9794006abee3bac65");
 return {schema:"p196-cap24-independent-validation/v1",scope:"Data, exact source/API identities, public-interface and constructor-layout checks only; no Lean compilation or mathematical enumeration.",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),results:checks,layouts};
}
