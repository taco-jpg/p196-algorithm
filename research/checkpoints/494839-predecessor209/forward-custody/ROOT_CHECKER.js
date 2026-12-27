function review(input,H,TH){
const out=[];const ck=(n,v)=>{out.push({label:n,pass:!!v});if(!v)throw Object.assign(Error(n),{checks:out})};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a?.git_blob===b?.git_blob&&a?.bytes===b?.bytes&&a?.sha256===b?.sha256;
const h=input.handoff.value,b=input.boundary.value,m=input.manifest.value,d=input.binding.value,c=input.candidate,p=input.parent,ns=input.nodes;
for(const k of ["handoff","boundary","index","manifest","binding"])ck(k+" pin",pe(H.pin(input[k].text),input[k].pin));
for(const k of ["boundary","index","manifest"])ck(k+" binding",pe(h[k],input[k].pin));
ck("candidate parent root",c.sha===h.candidate&&c.tree.sha===h.tree&&c.parents.length===1&&c.parents[0].sha===h.sole_parent&&p.sha===h.sole_parent);
ck("42 additive files",b.counts.owned_files===42&&b.counts.additions===42&&b.counts.modifications===0&&b.counts.deletions===0);
ck("15 fresh trees",Object.keys(ns).length===15);
for(const x of b.expected_and_actual_trees){const t=ns[x.sha];ck("tree "+x.sha,t.sha===x.sha&&!t.truncated&&TH(H,t.tree)===x.sha);const norm=a=>a.map(e=>[e.path,e.mode,e.type,e.sha]).sort();ck("entries "+x.sha,eq(norm(t.tree),norm(x.expected_entries)));}
let os=p.tree.sha,ss=c.tree.sha;
for(const x of b.ancestor_boundaries){const a=x.before,z=ns[ss];ck("ancestor "+x.path,a.sha===os&&!a.truncated&&TH(H,a.tree)===os&&z.sha===x.after.sha);const sib=t=>t.tree.filter(e=>e.path!==x.target_child).map(e=>[e.path,e.mode,e.type,e.sha]).sort();ck("siblings "+x.path,eq(sib(a),sib(z)));os=a.tree.find(e=>e.path===x.target_child)?.sha;ss=z.tree.find(e=>e.path===x.target_child)?.sha;}
ck("new owned directory",os===undefined);const ls=[];function walk(s,p){for(const e of ns[s].tree){if(e.type==="tree")walk(e.sha,p+e.path+"/");else ls.push({...e,path:p+e.path});}}walk(ss,h.owned_prefix+"/");
ck("42 actual leaves",ls.length===42);for(const f of b.files){const a=ls.find(e=>e.path===f.path);ck("leaf "+f.path,a?.sha===f.pin.git_blob&&a.mode==="100644"&&a.type==="blob");}
ck("manifest bindings",pe(m.authentication,h.authentication)&&pe(m.result,h.original_result)&&m.files.length===38);
ck("prior328 and576 reused",h.verification.custody_checks===328&&h.verification.failed===0&&h.verification.authentication_checks===576&&h.verification.authentication_failed===0);
ck("original source scope",m.counts.subjects===1&&m.counts.original_dependencies===23&&m.counts.printed_axioms===3&&h.official_producer.returncode===0&&h.historical_object_comparison.status==="MATCH");
const s=input.compressed.text.replace(/[\r\n]/g,""),alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
ck("base64",s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s));
const bytes=[];for(let i=0;i<s.length;i+=4){const a=alpha.indexOf(s[i]),b=alpha.indexOf(s[i+1]),c=s[i+2]==="="?0:alpha.indexOf(s[i+2]),d=s[i+3]==="="?0:alpha.indexOf(s[i+3]);bytes.push((a<<2)|(b>>4));if(s[i+2]!=="=")bytes.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")bytes.push(((c&3)<<6)|d);}
const z=h.historical_object_comparison.compressed,hd=H.utf8("blob "+bytes.length+"\0"),gb=new Uint8Array(hd.length+bytes.length);gb.set(hd);gb.set(bytes,hd.length);
ck("complete compressed identity",bytes.length===z.bytes&&H.sha1Bytes(gb)===z.git_blob&&H.sha256Bytes(bytes)===z.sha256&&input.compressed.response.sha===z.git_blob);
const n=d.current_official_original_row,o=d.historical_original_row;
ck("same source and raw bytes",pe(n.source,o.source)&&pe(n.source,h.official_producer.source)&&pe(n.object,o.object)&&pe(n.object,h.historical_object_comparison.raw));
ck("exact official transport",pe(n.transport.pin,z)&&n.transport.retained_commit===h.candidate&&n.transport.retained_path===input.compressed.path);
ck("mandatory raw gate",n.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL");
ck("historical and other qualifiers",d.binding_rules.historical_records_rewritten===false&&d.binding_rules.other_dependencies==="NO_QUALIFICATION_CHANGE"&&d.binding_rules.automatic_global_adoption===false);
ck("no automatic ledger adoption",d.canonical_acceptance===false&&d.ledger_adoption===false);
return{schema:"p196-forward-official-root-publication-binding-review-v1",status:"PASS",candidate:h.candidate,tree:h.tree,parent:h.sole_parent,ref:h.proposed_ref,checked:out.length,failed:0,checks:out,original_authentication576_reused:true,custody328_reused:true,raw_gzip_decode:"PENDING_BEFORE_INSTALL",binding_proposal:input.binding.pin,original_endpoint_requests:0,native_invocations:0};}
