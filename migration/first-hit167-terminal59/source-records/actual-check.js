return function check(H,T,actualRaw,operationsRaw,manifestRaw,forwardRaw){
 const A=JSON.parse(actualRaw),O=JSON.parse(operationsRaw),M=JSON.parse(manifestRaw),P=JSON.parse(forwardRaw),checks=[];
 const ck=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);};
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})});
 const tuple=e=>e?[e.mode,e.type,e.sha]:null,eq=(a,b)=>JSON.stringify(tuple(a))===JSON.stringify(tuple(b));
 const by=new Map;
 for(const r of A.providers){ck("unique-provider/"+r.sha,!by.has(r.sha));let entries;if(r.raw_provider_utf8!==undefined){ck("whole-provider/"+r.sha,JSON.stringify(H.pin(r.raw_provider_utf8))===JSON.stringify(r.provider_identity));const j=JSON.parse(r.raw_provider_utf8);ck("ordinary-complete-provider/"+r.sha,j.sha===r.sha&&j.truncated!==true);entries=j.tree;}else{entries=r.complete_immediate_entries;ck("complete-normalized-provider/"+r.sha,r.representation==="complete-hash-authenticated-immediate-entries");}
  ck("immediate-provider/"+r.sha,Array.isArray(entries)&&new Set(entries.map(e=>e.path)).size===entries.length&&entries.every(e=>typeof e.path==="string"&&!e.path.includes("/")&&e.path!==""&&e.path!=="."&&e.path!==".."));
  ck("raw-git-tree/"+r.sha,T(H,entries).sha===r.sha);by.set(r.sha,entries);
 }
 function commit(x,label){ck("commit-provider/"+label,JSON.stringify(H.pin(x.complete_provider_utf8))===JSON.stringify(x.provider_identity));const j=JSON.parse(x.complete_provider_utf8);ck("commit-binding/"+label,j.sha===x.commit&&j.tree.sha===x.tree);ck("ordered-parents/"+label,JSON.stringify(j.parents.map(p=>p.sha))===JSON.stringify(x.parents));}
 commit(A.base,"base");commit(A.candidate,"candidate");
 ck("fixed-candidate",A.candidate.commit==="dd4c6b85379159c4daef9765a4c0a462b9a9bd45"&&A.candidate.tree==="2fba9b73a09174cb6312b2ed223414456a35ad23");
 for(const [raw,key] of [[operationsRaw,"operations"],[manifestRaw,"manifest"],[forwardRaw,"forward_inverse"]])ck("literal-required-input/"+key,JSON.stringify(H.pin(raw))===JSON.stringify(A.required_inputs[key]));
 ck("base-fixed",A.base.commit==="13d9c5f9a1c35d4684abc57eded95b3cc8a08e2d"&&A.base.tree==="afb8316afd86537ed445f132bcdef01985f66a91");
 ck("candidate-original-parent",A.candidate.parents.length===2&&A.candidate.parents[0]===A.base.commit&&A.candidate.parents[1]==="4cfd9baeb7432833719ed757632e27f784ff1c41");
 function entries(sha){if(sha===null)return [];if(!by.has(sha))throw Error("missing complete tree/"+sha);return by.get(sha);}
 function lookup(root,path){let sha=root;const parts=path.split("/");for(let i=0;i<parts.length;i++){const e=entries(sha).find(e=>e.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")throw Error("lookup directory/"+path+"/"+i);sha=e.sha;}throw Error("empty lookup");}
 const leaves=[],dirs=[],boundaries=[];
 function walk(before,after,path){
  const old=entries(before),now=entries(after),bm=new Map(old.map(e=>[e.path,e])),am=new Map(now.map(e=>[e.path,e])),names=[...new Set([...bm.keys(),...am.keys()])].sort(),changes=[];
  for(const name of names){const b=bm.get(name)||null,a=am.get(name)||null,q=path?path+"/"+name:name;
   if(eq(b,a)){ck("unchanged-entry-metadata/"+q,b.size===undefined||a.size===undefined||b.size===a.size);boundaries.push({...clean(b),path:q,basename:name});continue;}
   changes.push({path:name,before:b?clean(b):null,after:a?clean(a):null});
   if(a?.type==="tree"&&(!b||b.type==="tree"))walk(b?.sha||null,a.sha,q);
   else {ck("actual-only-addition/"+q,!b&&a?.type==="blob"&&a.mode==="100644"&&Number.isSafeInteger(a.size));leaves.push({path:q,status:"A",before:null,after:{mode:a.mode,type:a.type,sha:a.sha,size:a.size}});}
  }
  const fw=new Map(old.map(e=>[e.path,clean(e)])),inv=new Map(now.map(e=>[e.path,clean(e)]));for(const c of changes){if(c.after)fw.set(c.path,c.after);else fw.delete(c.path);if(c.before)inv.set(c.path,c.before);else inv.delete(c.path);}
  ck("actual-forward/"+path,T(H,[...fw.values()]).sha===after);ck("actual-inverse/"+path,before?T(H,[...inv.values()]).sha===before:inv.size===0);
  dirs.push({path,before,after,changes,inverse_tree:before,created:before===null});
 }
 walk(A.base.tree,A.candidate.tree,"");
 leaves.sort((a,b)=>a.path.localeCompare(b.path));dirs.sort((a,b)=>a.path.localeCompare(b.path));boundaries.sort((a,b)=>a.path.localeCompare(b.path));
 ck("complete-operation-table",leaves.length===O.length&&new Set(O.map(o=>o.path)).size===O.length);
 for(let i=0;i<O.length;i++){const o=O[i],a=leaves[i];ck("exact-operation/"+o.path,o.path===a.path&&o.status==="A"&&o.before===null&&JSON.stringify(o.after)===JSON.stringify(a.after));}
 ck("source-forward-root",P.base_tree===A.base.tree&&P.candidate_tree===A.candidate.tree);ck("complete-source-actual-directories",dirs.length===P.recipes.length);
 const pr=new Map(P.recipes.map(x=>[x.path,x]));for(const d of dirs){const p=pr.get(d.path);ck("source-actual-directory/"+d.path,!!p&&(p.before?.sha||null)===d.before&&p.after.sha===d.after);}
 ck("complete-source-boundaries",boundaries.length===P.unchanged_boundaries.length);const pb=new Map(P.unchanged_boundaries.map(e=>[e.path,e]));for(const b of boundaries){const p=pb.get(b.path);ck("source-actual-boundary/"+b.path,!!p&&eq(b,p)&&(b.size===undefined||p.size===undefined||b.size===p.size));}
 const opm=new Map(O.map(o=>[o.path,o])),originals=new Map(M.rows.map(r=>[r.original_path,r]));ck("manifest-original-count",M.rows.length===620&&originals.size===620);
 const counts={};for(const r of M.rows){const e=lookup(A.candidate.tree,r.canonical_path);ck("preserved-current-original/"+r.original_path,eq(e,r.entry)&&(e?.size===r.entry.size||(r.canonical_disposition==="retain_exact_existing_opaque_alias"&&e?.size===undefined)));counts[r.canonical_disposition]=(counts[r.canonical_disposition]||0)+1;
  if(r.canonical_disposition==="retain_exact_existing_opaque_alias"){const b=lookup(A.base.tree,r.canonical_path);ck("exact-existing-alias/"+r.original_path,eq(b,r.entry)&&(b.size===undefined||b.size===r.entry.size)&&!opm.has(r.canonical_path));}
  else{const op=opm.get(r.canonical_path);ck("exact-added-content/"+r.original_path,!!op&&eq(op.after,r.entry)&&op.after.size===r.entry.size);if(r.canonical_disposition.startsWith("within_intake_")){const t=originals.get(r.alias_source_original_path);ck("exact-within-intake-alias/"+r.original_path,!!t&&t.canonical_path===r.canonical_path&&eq(t.entry,r.entry)&&t.entry.size===r.entry.size);}}
 }
 ck("exact-route-dispositions",counts.add_exact_content===496&&counts.retain_exact_existing_opaque_alias===101&&counts.within_intake_exact_content_alias===23);
 ck("fifteen-predecessors",M.predecessor_aliases.length===15);for(const p of M.predecessor_aliases){const b=lookup(A.base.tree,p.canonical_path),a=lookup(A.candidate.tree,p.canonical_path);ck("retained-modified-predecessor/"+p.original_path,eq(b,p.entry)&&eq(a,p.entry)&&(b.size===undefined||b.size===p.entry.size)&&(a.size===undefined||a.size===p.entry.size)&&!opm.has(p.canonical_path));}
 const br=entries(A.base.tree),ar=entries(A.candidate.tree);ck("protected-root-count",M.unchanged_roots.length===11);for(const p of M.unchanged_roots)ck("protected-root/"+p.path,eq(br.find(e=>e.path===p.path),p)&&eq(ar.find(e=>e.path===p.path),p));
 ck("scope",O.every(o=>o.path.startsWith("docs/")||o.path.startsWith("research/")));ck("metadata-still-separate",lookup(A.candidate.tree,"docs/audit/documentation_language_exceptions.json").sha==="d52e7ac7e72ec2556f977a9b32e7c9e819d1a163");
 ck("all-counts",O.length===505&&dirs.length===219&&boundaries.length===613&&M.counts.actual_A===505&&M.counts.actual_M===0&&M.counts.actual_D===0&&75634+O.length===76139);
 return {schema:"p196.fixed4cfd-actual-directory-check.v1",status:"PASS",base:A.base.commit,candidate:A.candidate.commit,base_tree:A.base.tree,candidate_tree:A.candidate.tree,counts:{additions:leaves.length,modifications:0,deletions:0,changed_directories:dirs.length,new_directories:dirs.filter(d=>d.created).length,unchanged_boundaries:boundaries.length,providers:by.size,conditions:checks.length,derived_files:76139},disposition_counts:counts,complete_actual_operations:leaves,complete_actual_directory_delta:dirs,complete_unchanged_boundaries:boundaries,checks,qualification:"Actual immutable directory proof only. Full unique-content preservation is linked to SOURCE; current Python/native execution, Root adoption and the separate metadata compositions remain outside this check.",current_native:null,current_python:null,root_adoption:null};
};
