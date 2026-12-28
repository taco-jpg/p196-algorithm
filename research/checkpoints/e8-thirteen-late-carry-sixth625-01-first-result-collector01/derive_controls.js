(function(X,plan,G,parse){
 const out={publisher:X.publisher,workflow:X.workflow},edits=[],checks=[];
 function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 function positions(s,q){const a=[];for(let i=0;(i=s.indexOf(q,i))>=0;i+=q.length)a.push(i);return a;}
 for(const e of plan){
  const s=out[e.target],pp=G.textPin(out.publisher),to=e.to??e.derive_to.replace("{publisher.bytes}",String(pp.bytes)).replace("{publisher.sha256}",pp.sha256),ix=positions(s,e.from);
  check("exact input count "+e.label,ix.length===e.count);
  let n=s,spans=ix.map((start,k)=>({before_start_utf16:start,after_start_utf16:start+k*(to.length-e.from.length)}));
  for(const start of [...ix].reverse())n=n.slice(0,start)+to+n.slice(start+e.from.length);
  edits.push({target:e.target,label:e.label,from:e.from,to,count:e.count,spans,before:G.textPin(s),after:G.textPin(n)});out[e.target]=n;
 }
 const reverse={...out};
 for(const e of [...edits].reverse()){
  check("inverse stage identity "+e.label,G.textPin(reverse[e.target]).git_blob===e.after.git_blob);
  for(const s of [...e.spans].reverse()){const t=reverse[e.target],i=s.after_start_utf16;check("inverse exact span "+e.label+" "+i,t.slice(i,i+e.to.length)===e.to);reverse[e.target]=t.slice(0,i)+e.from+t.slice(i+e.to.length);}
  check("inverse restored identity "+e.label,G.textPin(reverse[e.target]).git_blob===e.before.git_blob);
 }
 check("full publisher inverse",reverse.publisher===X.publisher);check("full workflow inverse",reverse.workflow===X.workflow);
 const b=parse(X.publisher,G),n=parse(out.publisher,G),defs=z=>[...z.top_level,...z.nested].filter(d=>d.kind==="def").sort((a,b)=>a.definition_start_utf16-b.definition_start_utf16),bf=defs(b),nf=defs(n);
 check("eleven functions",bf.length===11&&nf.length===11);
 for(let i=0;i<bf.length;i++){check("unchanged function header "+bf[i].name,bf[i].header===nf[i].header);if(bf[i].name!=="main")check("unchanged full function "+bf[i].name,bf[i].definition===nf[i].definition);}
 check("unchanged redirect class",b.top_level.find(d=>d.kind==="class").definition===n.top_level.find(d=>d.kind==="class").definition);
 const loop=s=>s.slice(s.indexOf("        for aid in sorted(EXPECTED):"),s.indexOf("        flush()\n        STATE.update(status="));
 check("entire original archive loop exact",loop(out.publisher)===loop(X.publisher));check("archive loop bytes4545",G.textPin(loop(out.publisher)).bytes===4545);
 return{publisher:out.publisher,workflow:out.workflow,inverse:{schema:"p196.e8.q13-native01-collector.positioned-complete-inverse.v1",baseline:{publisher:G.textPin(X.publisher),workflow:G.textPin(X.workflow)},current:{publisher:G.textPin(out.publisher),workflow:G.textPin(out.workflow)},groups:edits,poststage:null},api:{schema:"p196.e8.q13-native01-collector.complete-api.v1",baseline:b,current:n,functions:11,unchanged_headers:11,unchanged_complete_non_main_bodies:10,unchanged_class_body:true,archive_loop:{body:loop(out.publisher),pin:G.textPin(loop(out.publisher)),unchanged:true},runtime_python_executed:false},checks};
})