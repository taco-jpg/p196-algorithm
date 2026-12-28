function verifyCanonicalCustody(index,bodies,G){
 const checks=[];const check=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details?{details}:{})});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const get=role=>{const p=index.roles[role],t=bodies[p.git_blob];check("complete ordinary closure "+role,typeof t==="string"&&eq(G.textPin(t),p));return JSON.parse(t);};
 const fresh=get("freshCanonical"),manifest=get("authorManifest"),custody=get("authorCustody"),handoff=get("authorHandoff"),author=get("author"),whole=get("whole"),packet=get("packet"),input=get("authorWholeInputs");
 const prediction=input.prediction,commit=fresh.commit,current=new Map(fresh.current_nodes.map(n=>[n.path,n])),oldBySha=new Map(fresh.parent_nodes.map(n=>[n.sha,n]));
 check("fresh exact source candidate",commit.sha===index.candidate&&commit.tree.sha===index.tree&&commit.parents.length===1&&commit.parents[0].sha===index.parent);
 check("fixed parent metadata exact",fresh.parent_commit.sha===index.parent&&fresh.parent_commit.tree.sha===index.parent_tree);
 check("four complete new nodes",current.size===4&&prediction.nodes.length===4&&fresh.current_nodes.length===4);
 const norm=entries=>entries.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 for(const n of fresh.parent_nodes){check("complete parent tree "+n.sha,Array.isArray(n.tree)&&n.truncated===false&&G.treeHash(n.tree)===n.sha);check("unique parent entry names "+n.sha,new Set(n.tree.map(e=>e.path)).size===n.tree.length);}
 const parentOf=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",baseOf=p=>p.slice(p.lastIndexOf("/")+1);
 for(const n of prediction.nodes){const actual=current.get(n.path),prior=n.old_sha?oldBySha.get(n.old_sha):null;
   check("actual direct node complete "+n.path,!!actual&&actual.sha===n.sha&&actual.metadata.sha===n.sha&&actual.metadata.truncated===false&&G.treeHash(actual.metadata.tree)===n.sha);
   check("actual predicted complete entries "+n.path,eq(norm(actual.metadata.tree),norm(n.entries)));
   check("old node exists or new namespace "+n.path,n.old_sha?!!prior:prior===null);
   const expected=new Map((prior?.tree||[]).map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
   for(const child of prediction.nodes.filter(c=>c.path!==n.path&&parentOf(c.path)===n.path))expected.set(baseOf(child.path),{path:baseOf(child.path),mode:"040000",type:"tree",sha:child.sha});
   for(const a of prediction.additions.filter(a=>parentOf(a.path)===n.path)){check("new leaf absent in parent "+a.path,!expected.has(baseOf(a.path)));expected.set(baseOf(a.path),{path:baseOf(a.path),mode:"100644",type:"blob",sha:a.git_blob});}
   check("exact additive overlay "+n.path,eq(norm([...expected.values()]),norm(actual.metadata.tree)));
   const changedChildren=new Set(prediction.nodes.filter(c=>c.path!==n.path&&parentOf(c.path)===n.path).map(c=>baseOf(c.path)));
   for(const e of prior?.tree||[]){const a=actual.metadata.tree.find(x=>x.path===e.path);check("preserved old entry "+n.path+"/"+e.path,!!a&&(changedChildren.has(e.path)?e.mode==="040000"&&e.type==="tree"&&a.mode===e.mode&&a.type===e.type:eq(norm([a]),norm([e]))));}
 }
 check("source candidate root exact",current.get("").sha===index.tree&&G.treeHash(current.get("").metadata.tree)===index.tree);
 check("all43 ordinary additions",prediction.additions.length===43&&handoff.candidate_files.length===43&&prediction.overwrite_count===0&&prediction.deletion_count===0);
 const nodesBySha=new Map(fresh.current_nodes.map(n=>[n.sha,n.metadata]));
 function resolve(path){let node=nodesBySha.get(index.tree);const bits=path.split("/");for(let i=0;i<bits.length;i++){const e=node.tree.find(x=>x.path===bits[i]);if(!e)return null;if(i===bits.length-1)return e;if(e.type!=="tree")return null;node=nodesBySha.get(e.sha);if(!node)return null;}return null;}
 for(const a of prediction.additions){const e=resolve(a.path),t=bodies[a.git_blob],pin=typeof t==="string"?G.textPin(t):null;
   check("physical exact ordinary leaf "+a.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===a.git_blob&&e.size===a.bytes);
   check("physical complete source bytes "+a.path,!!pin&&pin.git_blob===a.git_blob&&pin.sha256===a.sha256&&pin.bytes===a.bytes);
   check("candidate handoff binding "+a.path,handoff.candidate_files.some(f=>f.path===a.path&&f.git_blob===a.git_blob&&f.sha256===a.sha256&&f.bytes===a.bytes));
 }
 let total=0;const identities=[];
 for(const f of manifest.files){const t=bodies[f.git_blob],p=typeof t==="string"?G.textPin(t):null;
   check("full author Git identity "+f.role,!!p&&p.git_blob===f.git_blob);
   check("full author SHA256 identity "+f.role,!!p&&p.sha256===f.sha256);
   check("full author byte length "+f.role,!!p&&p.bytes===f.bytes);total+=p.bytes;identities.push({role:f.role,path:f.path,pin:p,full_body_read:true});
 }
 check("complete51-body author custody",manifest.payload_count===51&&manifest.files.length===51&&new Set(manifest.files.map(f=>f.git_blob)).size===51&&total===manifest.total_bytes&&total===13156324);
 check("source API and dependency physical pins",resolve(handoff.source_path).sha===handoff.source.git_blob&&eq(handoff.source,index.source)&&eq(handoff.api,index.API)&&eq(handoff.dependencies,index.dependencies));
 check("subject author packet and current handoff",manifest.candidate===index.candidate&&manifest.tree===index.tree&&eq(manifest.packet,index.roles.packet)&&handoff.candidate===index.candidate&&handoff.tree===index.tree&&handoff.sole_parent===index.parent);
 check("full author custody exact authority",custody.candidate===index.candidate&&custody.tree===index.tree&&custody.sole_parent===index.parent&&eq(custody.source,index.source)&&eq(custody.packet,index.roles.packet)&&eq(custody.author,index.roles.author)&&eq(custody.whole,index.roles.whole)&&eq(custody.manifest,index.roles.authorManifest)&&custody.payload_count===51&&custody.total_bytes===total&&custody.identity_checks===153&&custody.failed===0);
 check("full author report exact current subject",author.candidate===index.candidate&&author.tree===index.tree&&author.sole_parent===index.parent&&eq(author.source,index.source)&&eq(author.api,index.API)&&eq(author.dependencies,index.dependencies)&&author.verification.combined_author_checks===2095&&author.independent_review===null&&author.compatible_map===null);
 check("author-only labels remain historically unreviewed",custody.independent_review===null&&custody.compatible_Heads_runtime_map===null&&custody.new_accepted_math_credit===0&&custody.detached_snapshot===false);
 check("same physical candidate in complete canonical report",whole.candidate===index.candidate&&whole.tree===index.tree&&whole.sole_parent===index.parent&&whole.new_ordinary_files===43&&whole.complete_changed_directories===4);
 check("packet retains uncompiled source-only scope",packet.status.includes("UNCOMPILED")&&packet.new_kernel_credit===0&&!packet.earlier_eighteen_theorem_dependency);
 check("no pending runtime input fabricated",handoff.accepted_dependencies.actual_heads_successor_map===null&&handoff.minimal_runtime_prerequisite.compatible_successor_map===null);
 check("full four-part finite preservation",handoff.finite_reproduction.parts.length===4&&handoff.finite_reproduction.whole_direct_readback_status.includes("NO_RECREATE")&&handoff.finite_reproduction.whole_direct_readback_status.includes("FOUR"));
 check("raw commit payload claim correctly excluded",whole.raw_commit_payload_hash_verified===false&&whole.commit_metadata_full_readback_verified===true);
 return{schema:"p196.phase7-nine-nonzero.genuine-canonical-custody-checks.v1",status:"PASS_FULL_CANDIDATE_AND_ORDINARY_CUSTODY",passed:checks.length,failed:0,checks,subject:{candidate:index.candidate,tree:index.tree,sole_parent:index.parent},fresh_current_nodes:4,complete_parent_nodes:3,new_ordinary_files:43,overwrites:0,deletions:0,author_primary_count:51,author_primary_bytes:total,author_full_identities:identities,raw_commit_payload_hash_verified:false,complete_commit_metadata_verified:true,original_requests:0,ownlog_requests:0,opaque_reads:0,LOCAL_reads:0,tree_creates:0,commit_creates:0,ref_actions:0,runtime_actions:0,detached_snapshot:false};
}
