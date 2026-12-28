function derivePostLateSource02Collector(oldSource,oldWorkflow,C,G){
 const indices=(s,t)=>{const out=[];for(let p=0;(p=s.indexOf(t,p))>=0;p+=t.length)out.push(p);return out;};
 function apply(text,specs){const groups=[];let current=text;for(const [label,old_text,new_text,count]of specs){const offsets=indices(current,old_text);if(!old_text||offsets.length!==count)throw Error(label+" exact count "+offsets.length);const before=G.textPin(current),next=current.split(old_text).join(new_text);groups.push({label,old_text,new_text,count,old_offsets_utf16:offsets,new_offsets_utf16:indices(next,new_text),before,after:G.textPin(next)});current=next;}return {text:current,groups};}
 const oldExpected=oldSource.match(/^EXPECTED = \{[\s\S]*?^\}/m)?.[0];if(!oldExpected)throw Error("EXPECTED block");
 const expected="EXPECTED = {\n"+C.artifacts.map(a=>"    "+a.id+": ("+a.bytes+", "+JSON.stringify(a.sha256)+", "+JSON.stringify(a.label)+"),").join("\n")+"\n}";
 const specs=[
 ["description","successful Phase-nine Fifth Carry624 SOURCE01 preparation","successful PostSeven/Late Foundation624 SOURCE02 preparation",1],
 ["collector identity","e8-phase-nine-fifth-carry624-source01-first-collector01","e8-postseven-late-foundation624-source02-first-collector01",3],
 ["producer run","ORIGINAL_RUN = 52188121482","ORIGINAL_RUN = "+C.producer.run,1],
 ["producer job","ORIGINAL_JOB = 161381209438","ORIGINAL_JOB = "+C.producer.job,1],
 ["producer head",'ORIGINAL_HEAD = "5678c3f2328262623695687b3ee293b80f12a274"',"ORIGINAL_HEAD = "+JSON.stringify(C.producer.head),1],
 ["two exact original tuples",oldExpected,expected,1],
 ["output prefix",'PREFIX = "reports/research/EightPhaseNineFifthCarry624Source01/52188121482"',"PREFIX = "+JSON.stringify(C.output_prefix),1],
 ["producer branch and workflow","e8-phase-nine-fifth-carry624-source-prepare01","e8-postseven-late-foundation624-source-prepare02",2],
 ["explicit receipt-first tuple","for aid in (18007437282, 18006169950):","for aid in ("+C.artifacts.map(a=>a.id).join(", ")+"):",1]
 ];
 const source=apply(oldSource,specs),pin=G.textPin(source.text),oldPin=G.textPin(oldSource);
 const wf=apply(oldWorkflow,[
 ["workflow title","successful Phase-nine Fifth Carry624 SOURCE01 publication","successful PostSeven/Late Foundation624 SOURCE02 publication",1],
 ["collector workflow identities","e8-phase-nine-fifth-carry624-source01-first-collector01","e8-postseven-late-foundation624-source02-first-collector01",7],
 ["publisher checkout and invocation path","e8_phase_nine_fifth_carry624_source01_first_collector01_v1","e8_postseven_late_foundation624_source02_first_collector01_v1",4],
 ["exact publisher byte guard","assert p.stat().st_size == "+oldPin.bytes,"assert p.stat().st_size == "+pin.bytes,1],
 ["exact publisher digest guard",oldPin.sha256,pin.sha256,1]
 ]);
 return {publisher:source.text,publisher_pin:pin,workflow:wf.text,workflow_pin:G.textPin(wf.text),source_groups:source.groups,workflow_groups:wf.groups};
}
