return function(H,C,p) {
 const checks=[],c=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
 const apply=(text,spans)=>{let at=0,out="";for(const e of spans){c("exact-edit-preimage:"+at,e.offset_utf16>=at&&text.slice(e.offset_utf16,e.offset_utf16+e.remove.length)===e.remove);out+=text.slice(at,e.offset_utf16)+e.insert;at=e.offset_utf16+e.remove.length;}return out+text.slice(at);};
 c("complete-before",C(H.pin(p.before.complete_utf8))===C(p.before.identity));
 c("complete-after",C(H.pin(p.after.complete_utf8))===C(p.after.identity));
 c("five-forward-and-inverse-spans",p.forward.length===5&&p.inverse.length===5);
 c("complete-forward",apply(p.before.complete_utf8,p.forward)===p.after.complete_utf8);
 c("complete-inverse",apply(p.after.complete_utf8,p.inverse)===p.before.complete_utf8);
 const decls=text=>{const matches=[...text.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];return matches.map((m,i)=>({name:m[3],private:!!m[1],kind:m[2],start:m.index,end:matches[i+1]?.index??text.length,header:text.slice(m.index,text.indexOf(":=",m.index)),body:text.slice(m.index,matches[i+1]?.index??text.length)}));};
 const old=decls(p.before.complete_utf8),now=decls(p.after.complete_utf8),by=new Map(now.map(d=>[d.name,d]));
 c("no-duplicate-source-declaration",new Set(old.map(d=>d.name)).size===old.length&&by.size===now.length);
 c("40-private-helpers-only",now.length===old.length+40&&now.filter(d=>!old.some(x=>x.name===d.name)).every(d=>d.private&&d.name.startsWith("memory_short_outer")));
 for(const d of old)c("unchanged-original-header:"+d.name,by.get(d.name)?.header===d.header);
 const pub=old.filter(d=>!d.private);c("eight-public-declarations",pub.length===8);
 for(const d of pub)c("literal-public-source:"+d.name,by.get(d.name)?.body===d.body);
 c("two-existing-proof-edits",p.forward.filter(e=>e.remove!=="").length===2&&p.forward.filter(e=>e.remove!=="").every(e=>e.remove==="  rfl"));
 c("all-original-namespace-and-options",p.before.complete_utf8.match(/^(?:namespace |open |set_option |import |#print axioms |end ).*$/gm).join("\n")===p.after.complete_utf8.match(/^(?:namespace |open |set_option |import |#print axioms |end ).*$/gm).join("\n"));
 c("no-new-admitted-proof-or-axiom",p.forward.every(e=>!(/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(e.insert))));
 const extract=text=>[...text.matchAll(/^private def (memory_short_([3-6])_(\d{3})_words) : List \(List Nat\) :=\n  ([\s\S]*?)(?=\n\nprivate theorem)/gm)].map(m=>({name:m[1],width:Number(m[2]),index:Number(m[3]),words:JSON.parse(m[4]),literal:m[0]}));
 const beforeChunks=extract(p.before.complete_utf8),afterChunks=extract(p.after.complete_utf8);
 c("550-unchanged-literal-word-definitions",beforeChunks.length===550&&afterChunks.length===550&&beforeChunks.every((x,i)=>x.literal===afterChunks[i].literal));
 c("10440-original-words",beforeChunks.reduce((s,x)=>s+x.words.length,0)===10440);
 for(const width of[5,6])for(let a=0;a<19;a++){
  const per=width===5?10:19,ws=beforeChunks.filter(x=>x.width===width),block=a?ws.slice((a-1)*per,a*per):[],actual=block.flatMap(x=>x.words),expected=[];
  if(a)for(let b=0;b<19;b++)for(let z=0;z<(width===5?10:19);z++)expected.push(width===5?[a,b,2*z,b,a]:[a,b,z,z,b,a]);
  const g=p.groups.find(g=>g.width===width&&g.outer===a);
  c("exact-original-outer-block:"+width+":"+a,C(actual)===C(expected)&&C(g.chunks)===C(block.map(x=>x.name))&&g.words===actual.length&&actual.length<=361);
 }
 return {schema:"p196.shortclosure-outer-partition.source-checks.v1",status:"PASS_SOURCE_PRESERVATION_ONLY",checks,summary:{checks:checks.length,old_declarations:old.length,new_declarations:now.length,public_declarations:pub.length,old_chunks:550,old_words:10440,changed_private_proof_bodies:2,new_private_helpers:40,local_equalities:38,maximum_local_words:361},actual_Lean:null,actual_kernel_replay:null};
};