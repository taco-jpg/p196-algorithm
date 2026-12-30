return function(H,files,indexRaw,descriptorRaw,mainRaw,readbackRaw,currentSource,relatedFixed244,currentPins){
const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass}),P=JSON.parse(descriptorRaw),I=JSON.parse(indexRaw),M=JSON.parse(mainRaw),R=JSON.parse(readbackRaw),same=(x,p)=>{const f=H.fingerprint(x);return f.bytes===p.bytes&&f.sha256===p.sha256&&f.git_blob_sha1===p.git_blob_sha1;};
ck("complete author eleven origins",I.member_count===11&&I.members.length===11&&Object.keys(files).length===11);
for(const row of I.members)ck("complete author body "+row.path,typeof files[row.path]==="string"&&same(files[row.path],row));
for(const [key,label]of [["source","candidate"],["exact_inverse","delta"],["main","main"],["own8_body_carrier","carrier"],["bounded11_origin_index","index"],["whole_readback","readback"]]){const p=currentPins[label];ck("descriptor whole "+key,P[key].bytes===p.bytes&&P[key].sha256===p.sha256&&P[key].git_blob_sha1===p.git_blob_sha1);}
ck("full audit held unchanged",same(files["source/OneEightLow111FourSmallBaseFutureFilterAudit.lean.txt"],P.full_unchanged_audit));
ck("author current source byte exact",files["source/OneEightLow111FourSmallBaseFutureFilter.lean.txt"]===currentSource);
function body(s){const start=s.indexOf("private theorem low100_high000_forces_one\n");if(start<0)return null;const tail=s.slice(start),end=tail.search(/\n(?:private theorem|def |theorem )/);return(end<0?tail:tail.slice(0,end)).trimEnd();}
ck("current private body equals reviewed244 correction",body(currentSource)!==null&&body(currentSource)===body(relatedFixed244));
ck("never-entered245 status retained",P.never_entered_native245===true&&M.native245_execution===0&&M.native245_failure===false);
ck("no fictitious245 failure prerequisite",P.no245_failure_DATA_requirement===true&&M.no_failure_DATA_required_for245===true);
ck("old current controls remain preimage",P.current_controller_unchanged===true&&M.current_controller_edited===false);
ck("author65 observations retained not executed",P.author_current_comparisons===65&&M.current_author_comparisons===65);
return{schema:"p196-source245-prefreeze-repair01-current-custody-joins-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),observations:rows,author_suite_repeated:0,native_or_provider_execution:0};
};