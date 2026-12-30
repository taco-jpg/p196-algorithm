return function(H,T,I){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=JSON.parse,cache=new Map();
 const ok=(v,id)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
 const pin=s=>{if(typeof s!=="string")throw Error("whole text required");if(!cache.has(s))cache.set(s,H.pin(s));return cache.get(s);};
 const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})});
 const sig=e=>e?[e.mode,e.type,e.sha]:null;
 const sameEntry=(a,b)=>same(sig(a),sig(b))&&(a?.size===undefined||b?.size===undefined||a.size===b.size);
 const hand=parse(I.HANDOFF),root=parse(I.ROOT_REVIEW),S=parse(I.SOURCE),M=parse(I.MANIFEST),A=parse(I.ACTUAL),P=parse(I.RECIPES),O=parse(I.OPERATIONS).operations,F=parse(I.FRONTIER).frontier,tab=parse(I.A_TABLE),L=parse(I.LANGUAGE_SOURCE),R=parse(I.README_SOURCE),RA=parse(I.README_ACTUAL),lm=parse(I.LANGUAGE_M_TABLE),rm=parse(I.README_M_TABLE),C=parse(I.CORRESPONDENCE),G=parse(I.GENERATED),fresh=parse(I.FRESH),focus=parse(I.FOCUSED),sr=parse(I.SOURCE_REPLAY),ar=parse(I.ACTUAL_REPLAY),rr=parse(I.README_REPLAY);
 ok(pin(I.HANDOFF).git_blob==="d8d65afddebb7c4906114cd362067dcf968a257f","fixed complete handoff");
 ok(pin(I.ROOT_REVIEW).git_blob==="c2f82da9f05afdd4c489ac842088e4ea2cde73cb"&&root.status==="PASS_COMPLETE_SOURCE_AND_DECLARED_TABLE_REPRODUCTIONS","genuine exact Root whole-content review");
 const artifactRoles={SOURCE:"SOURCE",MANIFEST:"MIGRATION_MANIFEST",ACTUAL:"ACTUAL_CORE",RECIPES:"FORWARD_INVERSE",OPERATIONS:"A_OPERATIONS",FRONTIER:"BASE_FRONTIER",A_TABLE:"A_TABLE",LANGUAGE_SOURCE:"LANGUAGE_SOURCE",LANGUAGE_BEFORE:"LANGUAGE_BEFORE",LANGUAGE_AFTER:"LANGUAGE_AFTER",LANGUAGE_M_TABLE:"LANGUAGE_M_TABLE",README_SOURCE:"README_SOURCE",README_ACTUAL:"README_ACTUAL",README_BEFORE:"README_BEFORE",README_AFTER:"README_AFTER",README_M_TABLE:"README_M_TABLE",CORRESPONDENCE:"SOURCE_CORRESPONDENCE",GENERATED:"GENERATED_INDEX",SOURCE_REPLAY:"SOURCE_REPLAY",ACTUAL_REPLAY:"ACTUAL_REPLAY",README_REPLAY:"README_REPLAY"};
 for(const [k,r] of Object.entries(artifactRoles))ok(same(pin(I[k]),hand.artifacts[r]),"whole exact handoff input "+k);
 ok(same(root.handoff,pin(I.HANDOFF))&&same(root.source,pin(I.SOURCE))&&same(root.source_replay,pin(I.SOURCE_REPLAY)),"genuine Root reuse joins");
 ok(same(sr.source,pin(I.SOURCE))&&sr.conditions===27643&&sr.record_count===1095&&sr.unique_roles_read===1095&&sr.whole_read_calls===1137&&sr.whole_read_bytes===103461846,"complete reused SOURCE result counters");
 ok(sr.checks.every(c=>c.pass===true)&&sr.core_conditions===16152&&same(sr.component_conditions,{original:5581,tree:5910}),"complete reused SOURCE condition record");
 const sourceRecords=new Map(S.records.map(r=>[r.role,r.identity])),readRoles=new Set();
 ok(sourceRecords.size===1095&&S.records.length===1095,"unique whole SOURCE role declarations");
 for(const r of sr.read_log){ok(same(sourceRecords.get(r.role),r.identity),"reused whole read log exact identity "+r.role);readRoles.add(r.role);}
 ok(readRoles.size===1095&&sr.read_log.length===1137&&sr.read_log.reduce((n,r)=>n+r.identity.bytes,0)===103461846,"complete reused read-log coverage and bytes");
 for(const r of S.records.filter(r=>r.storage==="inline"))ok(same(pin(r.inline_utf8),r.identity),"whole inline SOURCE code "+r.role);
 ok(root.source_conditions===27643&&root.source_replay_byte_identity===true&&root.A_table_conditions===4140&&root.separate_M_tables.conditions===8,"explicit reused Root complete SOURCE and table proofs");
 ok(same(root.A_table,pin(I.A_TABLE))&&same(root.separate_M_tables.language,pin(I.LANGUAGE_M_TABLE))&&same(root.separate_M_tables.navigation,pin(I.README_M_TABLE)),"exact qualified Root table identities");
 ok(ar.conditions===8656&&ar.status==="PASS"&&same(ar.actual,pin(I.ACTUAL))&&rr.conditions===91&&rr.status==="PASS"&&same(rr.correction,pin(I.README_SOURCE))&&same(rr.actual,pin(I.README_ACTUAL)),"exact separately reproduced ACTUAL and README results");
 const trees=new Map();
 function addTree(sha,es,label){
  ok(Array.isArray(es)&&new Set(es.map(e=>e.path)).size===es.length&&es.every(e=>typeof e.path==="string"&&e.path.length&&!e.path.includes("/")&&!e.path.includes("\0")&&/^[0-9a-f]{40}$/.test(e.sha)),"well-formed immediate tree "+label);
  ok(T(H,es).sha===sha,"raw Git tree identity "+label);
  if(trees.has(sha)){const old=trees.get(sha),em=new Map(es.map(e=>[e.path,e]));ok(old.length===es.length&&old.every(e=>sameEntry(e,em.get(e.path))),"consistent same-identity tree "+label);}
  else trees.set(sha,es.map(norm));
 }
 for(const [path,f] of Object.entries(F))if(f)addTree(f.sha,f.tree,"base frontier "+path);
 const providerIds=new Set();
 for(const p of A.providers){ok(!providerIds.has(p.sha),"unique ACTUAL provider "+p.sha);providerIds.add(p.sha);addTree(p.sha,p.tree,"ACTUAL "+p.sha);if(p.raw_provider_utf8){const q=parse(p.raw_provider_utf8);ok(q.sha===p.sha&&q.truncated===false,"whole nontruncated original provider "+p.sha);addTree(q.sha,q.tree,"raw provider "+p.sha);if(p.raw_identity)ok(same(pin(p.raw_provider_utf8),p.raw_identity),"provider whole body "+p.sha);}}
 ok(providerIds.size===724,"complete 724-provider actual domain");
 for(const r of L.recipes){if(r.before)addTree(r.before.sha,r.before.tree,"language before "+r.path);addTree(r.after.sha,r.after.tree,"language after "+r.path);}
 for(const r of R.recipes){addTree(r.before.sha,r.before.tree,"README before "+r.path);addTree(r.after.sha,r.after.tree,"README after "+r.path);}
 for(const p of RA.providers){ok(same(pin(p.complete_provider_utf8),p.identity),"whole README actual provider "+p.sha);const q=parse(p.complete_provider_utf8);ok(q.sha===p.sha,"README actual provider identity "+p.sha);if(p.kind==="tree"){ok(q.truncated===false,"nontruncated README actual tree "+p.path);addTree(q.sha,q.tree,"README actual "+p.path);}}
 ok(fresh.commits.length===6&&fresh.roots.length===4&&fresh.directories.length===38,"48 fresh ordinary Git provider reads");
 const freshCommits={};
 for(const p of fresh.commits){ok(same(pin(p.complete_provider_utf8),p.identity),"fresh whole commit response "+p.role);const q=parse(p.complete_provider_utf8);ok(q.sha===p.sha&&p.url.endsWith("/commits/"+p.sha),"fresh commit address "+p.role);freshCommits[p.role]=q;}
 for(const p of [...fresh.roots,...fresh.directories]){ok(same(pin(p.complete_provider_utf8),p.identity),"fresh whole tree response "+(p.path??p.role));const q=parse(p.complete_provider_utf8);ok(q.sha===p.sha&&q.truncated===false&&p.url.endsWith("/trees/"+p.sha),"fresh actual tree provider "+(p.path??p.role));addTree(q.sha,q.tree,"fresh "+(p.path??p.role));}
 const targets=[A.canonical_base,A.addition_candidate,A.metadata_candidate,R.candidate],commitRoles=["base-commit","A-commit","language-commit","README-commit"];
 for(let n=0;n<4;n++){const c=freshCommits[commitRoles[n]],want=targets[n];ok(c.sha===want.commit&&c.tree.sha===want.tree,"fresh actual target "+n);if(want.parents)ok(same(c.parents.map(p=>p.sha),want.parents),"fresh actual parents "+n);}
 ok(same(A.addition_candidate.parents,[A.canonical_base.commit,hand.fixed_original.after.commit])&&same(A.metadata_candidate.parents,[A.addition_candidate.commit])&&same(R.candidate.parents,[A.metadata_candidate.commit]),"fixed preserved ancestry with separately ordered metadata owners");
 for(const [side,role] of [["before","original-before-commit"],["after","original-after-commit"]]){const q=freshCommits[role];ok(q.sha===hand.fixed_original[side].commit&&q.tree.sha===hand.fixed_original[side].tree,"fixed original snapshot "+side);}
 function fullDelta(before,after,label){
  const queue=[{path:"",before,after}],changed=[],operations=[],boundaries=[];
  while(queue.length){const r=queue.shift();ok(r.before!==r.after,"changed tree pair "+label+" "+r.path);
   const b=r.before===null?[]:trees.get(r.before),a=r.after===null?[]:trees.get(r.after);
   ok(Array.isArray(b)&&Array.isArray(a),"complete independent delta provider "+label+" "+r.path);changed.push(r);
   const bm=new Map(b.map(e=>[e.path,e])),am=new Map(a.map(e=>[e.path,e]));
   for(const name of [...new Set([...bm.keys(),...am.keys()])].sort()){
    const x=bm.get(name)||null,y=am.get(name)||null,path=r.path?r.path+"/"+name:name;
    if(sameEntry(x,y)){boundaries.push({path,...Object.fromEntries(Object.entries(norm(y)).filter(([k])=>k!=="path"))});continue;}
    if(x?.type==="tree"||y?.type==="tree"){ok((!x||x.type==="tree")&&(!y||y.type==="tree"),"no tree/blob type replacement "+label+" "+path);queue.push({path,before:x?.sha||null,after:y?.sha||null});}
    else{const leaf=e=>e?{mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}:null;operations.push({status:x?(y?"M":"D"):"A",path,before:leaf(x),after:leaf(y)});}
   }
  }
  operations.sort((a,b)=>a.path.localeCompare(b.path));boundaries.sort((a,b)=>a.path.localeCompare(b.path));
  const restored={};
  for(const r of changed.slice().sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.length-a.path.length)){
   const es=new Map((r.after?trees.get(r.after):[]).map(e=>[e.path,{...e}]));
   for(const o of operations){const parent=o.path.includes("/")?o.path.slice(0,o.path.lastIndexOf("/")):"";if(parent!==r.path)continue;const name=o.path.split("/").at(-1);if(o.before)es.set(name,{path:name,...o.before});else es.delete(name);}
   for(const ch of changed){if(!ch.path)continue;const parent=ch.path.includes("/")?ch.path.slice(0,ch.path.lastIndexOf("/")):"";if(parent!==r.path)continue;const name=ch.path.split("/").at(-1);if(ch.before)es.set(name,{path:name,mode:"040000",type:"tree",sha:restored[ch.path]});else es.delete(name);}
   if(r.before===null){ok(es.size===0,"whole inverse empty directory "+label+" "+r.path);restored[r.path]=null;}
   else{const sha=T(H,[...es.values()]).sha;ok(sha===r.before,"whole independent inverse tree "+label+" "+r.path);restored[r.path]=sha;}
  }
  ok(restored[""]===before,"whole independent root inverse "+label);
  return {operations,changed,boundaries};
 }
 const da=fullDelta(A.canonical_base.tree,A.addition_candidate.tree,"A"),dl=fullDelta(A.addition_candidate.tree,A.metadata_candidate.tree,"language M"),dr=fullDelta(A.metadata_candidate.tree,R.candidate.tree,"README M");
 ok(da.operations.length===1372&&da.operations.every(o=>o.status==="A"&&o.before===null)&&da.changed.length===722&&da.boundaries.length===671,"exact actual A-only physical delta");
 ok(same(da.operations,O.map(o=>({status:o.status,path:o.path,before:o.before,after:o.after}))),"complete actual A operations equal sealed operations");
 ok(dl.operations.length===1&&dl.operations[0].status==="M"&&dl.changed.length===3&&dl.operations[0].path==="docs/audit/documentation_language_exceptions.json","exact actual language M");
 ok(dr.operations.length===1&&dr.operations[0].status==="M"&&dr.changed.length===5&&dr.boundaries.length===57&&dr.operations[0].path==="docs/history/migrations/first-hit163-terminal58-reconciliation/README.md","exact actual README M");
 const declaredRecipes=new Map(P.recipes.map(r=>[r.path,r]));
 ok(declaredRecipes.size===722&&da.changed.every(r=>{const p=declaredRecipes.get(r.path);return p&&(p.before?.sha||null)===r.before&&p.after.sha===r.after;}),"all 722 actual changes match forward recipes");
 ok(P.unchanged_boundaries.length===671&&P.unchanged_boundaries.every((b,n)=>b.path===da.boundaries[n].path&&sameEntry(b,da.boundaries[n])),"all 671 unchanged boundaries match actual tree");
 function leaf(root,path){
  let sha=root;const names=path.split("/");
  for(let n=0;n<names.length;n++){const es=trees.get(sha);if(!es)throw Error("missing path provider "+root+" "+path+" "+n);const e=es.find(e=>e.path===names[n]);if(!e)throw Error("missing path leaf "+root+" "+path+" "+n);if(n===names.length-1)return e;if(e.type!=="tree"||e.mode!=="040000")throw Error("non-tree ancestor "+path);sha=e.sha;}
 }
 for(const p of fresh.directories)ok(leaf(R.candidate.tree,p.path).sha===p.sha,"fresh directory bound to actual canonical path "+p.path);
 const opMap=new Map(O.map(o=>[o.path,o])),originals=new Set(),destinations=new Set(),policies=M.status_policies;
 ok(M.rows.length===1360&&M.predecessor_aliases.length===12&&Object.keys(policies).length===176,"complete original correspondence and status domains");
 for(const [id,p] of Object.entries(policies))ok(pin(JSON.stringify(p)).git_blob===id&&typeof p.original_status==="string"&&typeof p.reference_policy==="string","exact status-policy body "+id);
 ok(M.rows.filter(r=>r.original_change==="A").length===1348&&M.rows.filter(r=>r.original_change==="M").length===12&&M.rows.every(r=>["A","M"].includes(r.original_change)),"complete fixed original change partition");
 for(const row of M.rows){
  ok(!originals.has(row.original_path)&&!destinations.has(row.canonical_path),"unique current original and canonical path "+row.original_path);originals.add(row.original_path);destinations.add(row.canonical_path);
  const o=opMap.get(row.canonical_path),e=leaf(A.addition_candidate.tree,row.canonical_path);
  ok(o&&sameEntry(o.after,row.entry)&&sameEntry(e,row.entry)&&e.size===row.entry.size&&(row.complete_body_identity?(e.size===row.complete_body_identity.bytes&&e.sha===row.complete_body_identity.git_blob):row.body_custody==="opaque original Git blob; exact mode/object/size preserved"),"literal physical current original "+row.original_path);
  ok(Object.hasOwn(policies,row.policy)&&/^(docs|research)\//.test(row.canonical_path),"subject path and explicit status "+row.original_path);
 }
 const generatedPaths=new Set(G.map(g=>g.path));
 ok(G.length===12&&generatedPaths.size===12&&O.filter(o=>!destinations.has(o.path)).every(o=>generatedPaths.has(o.path)),"only twelve declared generated support additions");
 for(const g of G){const e=leaf(A.addition_candidate.tree,g.path);ok(e.sha===g.identity.git_blob&&e.size===g.identity.bytes&&e.mode==="100644","actual generated support identity "+g.path);}
 const aliasMap=new Map(tab.retained_predecessor_aliases.map(a=>[a.original_path,a]));
 for(const a of M.predecessor_aliases){const b=leaf(A.canonical_base.tree,a.canonical_path),e=leaf(A.addition_candidate.tree,a.canonical_path),r=aliasMap.get(a.original_path);ok(sameEntry(b,e)&&e.sha===a.git_blob&&e.size===a.bytes&&e.mode===a.mode&&r&&r.identity.git_blob===a.git_blob&&r.identity.bytes===a.bytes&&r.canonical_path===a.canonical_path,"exact existing predecessor preserved "+a.original_path);}
 ok(tab.new_files.length===1372&&new Set(tab.new_files.map(r=>r.path)).size===1372&&tab.retained_predecessor_aliases.length===12,"complete A table row and alias domains");
 for(const r of tab.new_files){const o=opMap.get(r.path),origin=M.rows.find(m=>m.canonical_path===r.path),support=G.find(g=>g.path===r.path),id=origin?.complete_body_identity||support?.identity;ok(id?r.sha256===id.sha256:!!origin&&origin.body_custody==="opaque original Git blob; exact mode/object/size preserved"&&!Object.hasOwn(r,"sha256"),"exact A-table whole-content SHA256 or qualified absence "+r.path);ok(o&&o.status==="A"&&o.before===null&&r.blob===o.after.sha&&r.mode===o.after.mode&&r.bytes===o.after.size&&r.post09c8_stage==="first-hit163-terminal58-reconciliation","every A table row binds actual addition "+r.path);}
 ok(tab.counts.added===1372&&tab.counts.modified===0&&tab.counts.deleted===0&&tab.counts.base_files===73129&&tab.counts.target_files===74501&&same(tab.source_target,{commit:A.addition_candidate.commit,tree:A.addition_candidate.tree}),"A-only table target and derived count");
 ok(M.rows.filter(r=>r.complete_body_identity===null).length===167&&tab.new_files.filter(r=>!Object.hasOwn(r,"sha256")).length===167,"all 167 opaque original paths retain qualified absent SHA256");
 ok(tab.within_attachment_aliases.length===0&&tab.inline_originals.length===0&&tab.opaque_content_aliases.length===0,"no undeclared extra alias mechanism");
 ok(C.rows.length===143&&new Set(C.rows.map(r=>r.path)).size===143,"complete 143 source correspondence paths");
 for(const r of C.rows){const m=M.rows.find(m=>m.original_path===r.path),e=leaf(A.addition_candidate.tree,r.canonical_path);ok(m&&m.canonical_path===r.canonical_path&&same(r.identity,m.complete_body_identity)&&e.sha===r.identity.git_blob&&e.size===r.identity.bytes&&r.policy===m.policy,"actual source and theorem correspondence "+r.path);}
 const protectedEntries=trees.get(A.canonical_base.tree).filter(e=>!["docs","research"].includes(e.path));
 ok(protectedEntries.length===11,"eleven protected original root entries");
 for(const b of protectedEntries)for(const c of [A.addition_candidate,A.metadata_candidate,R.candidate])ok(sameEntry(b,trees.get(c.tree).find(e=>e.path===b.path)),"literal operative root "+c.commit+" "+b.path);
 for(const [label,mt,d,beforeRaw,afterRaw] of [["language",lm,dl,I.LANGUAGE_BEFORE,I.LANGUAGE_AFTER],["README",rm,dr,I.README_BEFORE,I.README_AFTER]]){
  ok(mt.new_files.length===0&&mt.removed_files.length===0&&mt.modified_files.length===1&&mt.counts.added===0&&mt.counts.modified===1&&mt.counts.deleted===0,"separate one-M table "+label);
  const o=mt.modified_files[0];ok(same(d.operations[0],{status:o.status,path:o.path,before:o.before,after:o.after})&&same(o.before_identity,pin(beforeRaw))&&same(o.after_identity,pin(afterRaw)),"exact M table actual byte identities "+label);
  ok(same(mt.prior_A_table,pin(I.A_TABLE))&&mt.admission_requirement.includes("must not be passed to")&&mt.authority===null,"separate M ownership preserves A-only helper "+label);
 }
 const ls=L.language.append,lb=I.LANGUAGE_BEFORE,la=I.LANGUAGE_AFTER;
 ok(H.utf8(lb.slice(0,ls.utf16_offset)).length===ls.utf8_offset&&lb.slice(0,ls.utf16_offset)+ls.insert_utf8+lb.slice(ls.utf16_offset)===la&&la.slice(0,ls.utf16_offset)+la.slice(ls.utf16_offset+ls.insert_utf8.length)===lb,"complete language byte forward and inverse");
 const oldLanguage=parse(lb),newLanguage=parse(la);
 ok(oldLanguage.exceptions.length===217&&newLanguage.exceptions.length===223&&same(newLanguage.exceptions.slice(0,217),oldLanguage.exceptions)&&same(newLanguage.exceptions.slice(217),lm.exact_exception_additions),"all 217 prior exceptions literal plus exact six");
 ok(same(Object.fromEntries(Object.entries(oldLanguage).filter(([k])=>k!=="exceptions")),Object.fromEntries(Object.entries(newLanguage).filter(([k])=>k!=="exceptions"))),"all unrelated language metadata literal");
 const rs=R.span,before=I.README_BEFORE,after=I.README_AFTER;
 ok(H.utf8(before.slice(0,rs.utf16_offset)).length===rs.utf8_offset&&before.slice(rs.utf16_offset,rs.utf16_offset+rs.old_utf8.length)===rs.old_utf8,"exact README byte coordinate");
 ok(before.slice(0,rs.utf16_offset)+rs.new_utf8+before.slice(rs.utf16_offset+rs.old_utf8.length)===after&&after.slice(0,rs.utf16_offset)+rs.old_utf8+after.slice(rs.utf16_offset+rs.new_utf8.length)===before,"complete README byte forward and inverse");
 ok(rs.new_utf8.includes("authoritative [open mathematical problems](../../../../docs/OPEN_PROBLEMS.md)")&&rs.new_utf8.includes("reports generated document and formalization coverage"),"correct authoritative mathematical backlog and generated coverage");
 let oldRow=tab;for(const k of rm.exact_prior_A_row.field_pointer)oldRow=oldRow[k];
 ok(same(oldRow,rm.exact_prior_A_row.value)&&same(pin(JSON.stringify(oldRow,null,2)+"\n"),rm.exact_prior_A_row.identity),"exact immutable historical A row");
 ok(same(rm.current_canonical_row,{...oldRow,blob:pin(after).git_blob,bytes:pin(after).bytes,sha256:pin(after).sha256}),"separate current README row without historical rewrite");
 for(const r of L.language.english_readings){const f=leaf(A.addition_candidate.tree,r.frozen_path),e=leaf(A.addition_candidate.tree,r.path);ok(f.sha===r.original_identity.git_blob&&f.size===r.original_identity.bytes&&e.sha===r.identity.git_blob&&e.size===r.identity.bytes,"original and complete English reading physically preserved "+r.path);}
 ok(L.language.english_readings.length===6,"six exact English-reading pairs");
 for(const link of fresh.README_resolved_links)ok(!!leaf(R.candidate.tree,link),"live final README destination "+link);
 for(const nav of R.navigation_targets){const e=leaf(R.candidate.tree,"docs/"+nav.path);ok(sameEntry(e,nav),"actual authoritative or coverage target "+nav.path);}
 const legacy=M.rows.filter(r=>/494839|2fda/.test(r.canonical_path));
 ok(legacy.length===3&&legacy.every(r=>r.canonical_path.startsWith("docs/history/infrastructure/verification/")&&r.entry.mode==="100644"&&r.entry.type==="blob"),"only three exact inert historical workflow basename exceptions");
 const original58=Object.values(policies).filter(p=>p.original_status.startsWith("Exact Original58 ")),outcomes={};
 for(const p of original58){const m=/^Exact Original58 ([^;]+); module ([^,]+), source ([0-9a-f]{40})\. (.+)$/.exec(p.original_status);ok(!!m&&m[4]===focus.original58_status_classification.common,"complete original58 disposition and qualification "+p.subject_scope);outcomes[m[1]]=(outcomes[m[1]]||0)+1;}
 ok(original58.length===73&&same(outcomes,{"CONSUMED_COMPLETE / REJECTED":10,"CONSUMED_COMPLETE / PASS":16,"EXPLICIT_UNINVOKED / UNINVOKED_MISSING_ACCEPTED_SUPPLIER":47}),"all original58 outcomes remain distinct");
 ok(focus.records.length===14,"fourteen independent focused whole readings");
 const bodies={};
 for(const r of focus.records){ok(same(pin(r.complete_utf8),r.identity),"focused complete body identity "+r.path);const e=leaf(R.candidate.tree,r.path);ok(e.sha===r.identity.git_blob&&e.size===r.identity.bytes,"focused body reachable in actual corrected tree "+r.path);bodies[r.identity.git_blob]=r.complete_utf8;}
 const restore=parse(bodies.af650c006b7fdb96ffffa3e24b1a4ed5f1241146),std1=parse(bodies["0cccbd8d00cbbd8260e1db6c814bd3d9fbeab98a"]),std2=parse(bodies.b2b15a9524f7b8fec00d4be740be6c0943f64606),uninvoked=parse(bodies["32a34b34d09578ac18dd0b56d3bf1a3f851ef56f"]),rejected=parse(bodies.bfc74bd805a438ba7b6faabc5caef0dbe2942ed9),counter=parse(bodies.cc42020803a46fde162fc14b17f8d35e31fe484c),repair=parse(bodies["4140d34c035df0757c8519ae3c8f3c072c353fdc"]);
 ok(restore.status==="APPROVED_EXACT_ORIGINAL16_FOR_RESTORE_ONLY"&&restore.provider_replays===0&&restore.new_source_invocations===0&&restore.scope.includes("no independent object replay or binary reread"),"historical restoration scope is not current native verification");
 ok(std1.status==="CONSUMED_REJECTED_NO_OBJECT"&&std1.accepted===false&&std1.object_emitted===false&&std1.actual_exit===1,"Std1 original failed identity remains rejected");
 ok(std2.status==="PASS"&&std2.result_class==="STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY"&&std2.separate_replay_or_imported_type_acceptance===false&&bodies["97af87b772b78410a0cd1ca659eb70d946dffd1e"].includes("(hExcess : ¬(a=13 ∧ sa=1))"),"Std2 exact original source scope retains public hExcess");
 ok(uninvoked.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&uninvoked.original_invocations===0&&rejected.status==="REJECTED"&&rejected.original_invocations===1&&!rejected.adoptable_object,"uninvoked and rejected original low-eighth sources stay distinct");
 ok(repair.changes.some(x=>x.includes("add explicit independent row5 seventh≤8 to four public helper declarations"))&&repair.result.includes("no compilation claim"),"low-eighth repair preserves changed-hypothesis qualification");
 ok(counter.status==="GENUINE_SOURCE_REVIEW_PASSED_NATIVE_COMPILATION_PENDING"&&counter.mathematical_admission===false&&counter.conjecture==="OPEN","counterexample source-only status preserves unresolved P196");
 const cp=parse(bodies.de0bca0079519cc9998bc863a68a62def906a1ac);
 ok(cp.decision==="PASS_SOURCE_ONLY_STRICT_NATIVE_PENDING"&&cp.mathematical_findings.scope.includes("does not refute a guarded continuation theorem or prove/disprove the actual196 conjecture"),"counterexample rejects only specified universal lift");
 ok(after.includes("P196 remains unresolved")&&after.includes("low-eighth repair adds an independent row5 seventh<=8 hypothesis to four helper declarations")&&after.includes("Original095: one pass")&&after.includes("No terminal admission is inferred for097 or098")&&after.includes("canonical_pool_admission"),"navigation retains critical historical and conditional distinctions");
 ok(Object.values(M.no_new_acceptance).every(v=>v===null)&&S.authority===null&&A.root_adoption===null&&R.root_adoption===null,"no undeclared current mathematical acceptance");
 return {schema:"p196.fixed9040.independent-physical-review-result.v1",status:"PASS_INDEPENDENT_ACTUAL_PHYSICAL_INTAKE_WITH_SEPARATE_METADATA_TRANSITIONS",conditions:checks.length,checks,source:pin(I.SOURCE),actual:pin(I.ACTUAL),A_table:pin(I.A_TABLE),candidates:{A:A.addition_candidate,language:A.metadata_candidate,README:R.candidate},complete_delta:{A:{added:1372,modified:0,deleted:0,directories:722,unchanged_boundaries:671},language:{added:0,modified:1,deleted:0,directories:3},README:{added:0,modified:1,deleted:0,directories:5,unchanged_boundaries:57}},preservation:{original_paths:1360,whole_current_original_path_identities:1193,opaque_current_original_path_identities:167,qualified_reused_unique_whole_bodies:1058,retained_predecessors:12,generated_support:12,source_correspondence:143,status_policies:176,original58_outcomes:outcomes},fresh_Git:{commits:6,roots:4,additional_directories:38,whole_providers:48,identity:pin(I.FRESH)},focused_readings:{records:14,identity:pin(I.FOCUSED)},qualified_reuse:{Root:pin(I.ROOT_REVIEW),SOURCE_replay:pin(I.SOURCE_REPLAY),required_roles:1095,whole_read_bytes:103461846,reexecuted_complete_SOURCE_here:false},reproductions:{ACTUAL:pin(I.ACTUAL_REPLAY),README:pin(I.README_REPLAY)},current_Lean:null,Python:null,native:null,Root_adoption:null,ref_mutations:0};
};