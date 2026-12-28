function(B,W,C,G){
 const all=[],replace=(s,b,a,n,label)=>{const actual=s.split(b).length-1;if(actual!==n)throw Error(label+" count "+actual+" != "+n);const t=s.split(b).join(a);all.push({label,before:b,after:a,occurrences:n,input:G.textPin(s),output:G.textPin(t)});return t;};
 const oldSlug="e8-sixth03-carry624-native01-first-result-collector01",oldCI="e8_sixth03_carry624_native01_first_result_collector01_v1",oldProducer="e8-hosted-sixth03-carry624-01";
 let s=B;
 s=replace(s,'"""Preserve exact successful Sixth03 single-module native-result artifacts as immutable Git objects only."""','"""Preserve exact failed Seam/Heads native01 artifacts as immutable Git objects only; no acceptance."""',1,"publisher scope");
 s=replace(s,oldSlug,C.slug,3,"collector identity");
 s=replace(s,"ORIGINAL_RUN = 52173257909","ORIGINAL_RUN = "+C.run,1,"producer run");
 s=replace(s,"ORIGINAL_JOB = 161333094714","ORIGINAL_JOB = "+C.job,1,"producer job");
 s=replace(s,'ORIGINAL_HEAD = "0dee579d163d21e6ef60b6fa015dbfbff981211e"',"ORIGINAL_HEAD = "+JSON.stringify(C.head),1,"producer head");
 const oldDict=B.match(/EXPECTED = \{[\s\S]*?\n\}/)[0],dict="EXPECTED = {\n    "+C.receipt.id+": ("+C.receipt.bytes+", "+JSON.stringify(C.receipt.sha256)+', "original_upload_receipt"),\n    '+C.data.id+": ("+C.data.bytes+", "+JSON.stringify(C.data.sha256)+', "original_output"),\n}';
 s=replace(s,oldDict,dict,1,"exact original artifact allowlist");
 s=replace(s,'PREFIX = "reports/research/EightSixth03Carry624Native01/52173257909"',"PREFIX = "+JSON.stringify(C.output_prefix),1,"original preservation path");
 s=replace(s,oldProducer,C.producer_slug,2,"producer workflow identity");
 s=replace(s,'original["status"] == "completed" and original["conclusion"] == "success"','original["status"] == "completed" and original["conclusion"] == "failure"',1,"exact observed producer failure");
 s=replace(s,'jobs["jobs"][0]["conclusion"] == "success"','jobs["jobs"][0]["conclusion"] == "failure"',1,"exact observed job failure");
 s=replace(s,"for aid in sorted(EXPECTED):","for aid in ("+C.receipt.id+", "+C.data.id+"):",1,"explicit fixed receipt-first acquisition order");
 const pg=all.splice(0),sp=G.textPin(s);let y=W;
 y=replace(y,"name: E8 immutable original successful Sixth03 single-module native result publication","name: E8 immutable original Seam Heads native01 partial result publication",1,"workflow title");
 y=replace(y,oldSlug,C.slug,7,"workflow collector identity");
 y=replace(y,oldCI,C.ci,4,"workflow runtime path");
 y=replace(y,"assert p.stat().st_size == 15176","assert p.stat().st_size == "+sp.bytes,1,"publisher byte guard");
 y=replace(y,"e51b01e4c36eff5f37dfa175a22b3e9d200ac44b81e06173471b2aab6fb80e79",sp.sha256,1,"publisher digest guard");
 const wg=all.splice(0);for(const[b,t,gs]of [[B,s,pg],[W,y,wg]]){let r=t;for(const c of gs.slice().reverse()){if(r.split(c.after).length-1!==c.occurrences)throw Error("inverse count "+c.label);r=r.split(c.after).join(c.before);}if(r!==b)throw Error("inverse bytes");}
 return{publisher:s,workflow:y,publisher_groups:pg,workflow_groups:wg};
}
