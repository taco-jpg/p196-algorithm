function verifyFifthCollectorCustody(h,manifest,custody,readbacks,author,packet,whole,publication,T,G){
 const checks=[],c=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>G.textPin(t),files=[...whole.added_files,...publication.added_files],byPath=new Map(files.map(x=>[x.path,x]));
 c("all41 physical files unique",files.length===41&&byPath.size===41);
 c("all38 primary complete payloads",manifest.payloads.length===38&&manifest.full_payloads===38&&custody.full_payloads===38);
 let bytes=0;for(const f of manifest.payloads){const got=pin(T[f.role]);for(const k of ["git_blob","sha256","bytes"])c("full payload "+f.role+" "+k,got[k]===f.pin[k]);c("full physical payload "+f.role,byPath.get(f.path)?.sha===f.pin.git_blob);bytes+=got.bytes;}
 c("full byte total",bytes===2100788&&manifest.full_bytes===bytes&&custody.full_bytes===bytes);
 c("exact author custody subject",custody.candidate===h.candidate.commit&&custody.tree===h.candidate.tree&&custody.parent===h.candidate.sole_parent);
 c("exact manifest subject",manifest.candidate===h.candidate.commit&&manifest.tree===h.candidate.tree);
 for(const key of ["packet","author","whole","manifest","readbacks"])c("full custody pin "+key,eq(custody[key],pin(T[key])));
 c("handoff all41 paths",h.physical_additions.length===41);for(const f of h.physical_additions)c("handoff physical "+f.role,byPath.get(f.path)?.sha===f.pin.git_blob&&eq(pin(T[f.role]),f.pin));
 c("handoff exact selected packet",eq(h.packet,pin(T.packet)));
 c("custody no first ref",custody.first_ref===null&&h.first_ref===null);
 c("custody no actual source admission",custody.actual_source_admission===null&&custody.actual_source_freeze===null&&custody.native_result===null);
 c("root exclusive acquisition",h.root_is_exclusive_activation_original_and_admission_owner===true&&custody.root_exclusive_activation===true);
 c("no author operational action",Object.values(custody.actions).every(x=>x===0));
 c("author body full pin",eq(h.author,pin(T.author)));c("full manifest/handoff binding",eq(h.manifest,pin(T.manifest))&&eq(h.custody,pin(T.custody))&&eq(h.readbacks,pin(T.readbacks)));
 c("selected code remains exact",eq(h.publisher,pin(T.publisher))&&eq(h.workflow,pin(T.workflow)));
 return{schema:"p196.fifth-source03-collector.independent-full-custody.v1",status:"PASS",passed:checks.length,failed:0,checks,full_primary_payloads:38,full_primary_bytes:bytes,physical_files:41,original_requests:0,compiler_calls:0,ref_writes:0};
}