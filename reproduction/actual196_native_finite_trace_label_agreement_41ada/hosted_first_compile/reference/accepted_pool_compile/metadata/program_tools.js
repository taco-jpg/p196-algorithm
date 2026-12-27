function createProgramTools(I,F,H,N){
const C=I.config,donor=I.donor,pin=p=>H.identity(F[p]),D={};
function sorted(x){return Array.isArray(x)?x.map(sorted):(x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x)}
function put(p,x){F[p]=typeof x==='string'?x:JSON.stringify(sorted(x),null,2)+'\n'}
function editor(p,raw=donor[p],parentCommit=C.donor_commit,parentPath=C.donor_prefix+'/'+p){
let text=raw;const edits=[];
function replace(from,to,expected){const count=text.split(from).length-1;if(!from||from===to||count===0||(expected!==undefined&&count!==expected))throw Error('Exact edit count '+p+' '+from.slice(0,95)+' observed='+count);text=text.split(from).join(to);edits.push({from,to,count});}
function names(){for(const[a,b]of [['native_signed_capture_semantics',C.slug],['native-signed-capture-semantics',C.dash],['NativeSignedCaptureSemantics',C.name],['NATIVE_SIGNED_CAPTURE_SEMANTICS',C.upper]])if(text.includes(a))replace(a,b);}
function replaceBlock(start,end,to){const a=text.indexOf(start),b=text.indexOf(end,a+start.length);if(a<0||b<0)throw Error('Missing exact block '+p);replace(text.slice(a,b),to,1);}
function finish(){let inverse=text;for(const e of [...edits].reverse()){const n=inverse.split(e.to).length-1;if(e.to===''||n!==e.count)throw Error('Ambiguous inverse '+p+' '+e.to.slice(0,80)+' '+n+'/'+e.count);inverse=inverse.split(e.to).join(e.from);}if(inverse!==raw)throw Error('Inverse mismatch '+p);
put(p,text);D[p]={schema:'p196-exact-source-derivation-v1',path:p,parent_commit:parentCommit,parent_path:parentPath,parent:H.identity(raw),derived:H.identity(text),edits,operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),exact_forward:true,exact_inverse:true,subject_calls:0};return text;}
return {replace,names,replaceBlock,finish,get:()=>text};
}
return {C,donor,F,H,N,pin,put,editor,D};
}
return createProgramTools;
