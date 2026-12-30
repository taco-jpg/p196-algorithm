function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const e=I.endpoint,ending="end "+I.module+"\n";
if(!I.parent.source.raw.endsWith(ending))throw Error("parent namespace end");
const added="\ntheorem "+e.name+"\n    "+e.domain+" :\n    "+e.result+" := "+e.proof+"\n\n#print axioms "+e.name+"\n";
const source=I.parent.source.raw.slice(0,-ending.length)+added+ending;
const audit=I.parent.audit.raw+"\nexample : ∀ "+e.domain+",\n    "+e.result+" := by\n  exact "+I.module+"."+e.name+"\n\n#print axioms "+I.module+"."+e.name+"\n";
const d=P.decl(source,"theorem "+e.name);if(d.names.length!==e.arity)throw Error("arity");
const pm=JSON.parse(I.parent.metadata.raw);
const metadata=JSON.stringify({...pm,schema:"p196-four-eighteen-next-endpoints-v1",status:I.status,endpoints:[...pm.endpoints,{name:e.name,arity:e.arity,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result}],source:pin(source),audit:pin(audit),parent_source:I.parent.source.pin,parent_audit:I.parent.audit.pin,native:0},null,2)+"\n";
const delta=JSON.stringify({schema:"p196-four-eighteen-next-delta-v1",parent:I.parent.source.pin,current:pin(source),source_addition:added,audit_addition:audit.slice(I.parent.audit.raw.length),whole_source_inverse:source.replace(added,"")===I.parent.source.raw,whole_audit_prefix:audit.startsWith(I.parent.audit.raw),new_endpoint:e.name,arity:e.arity,native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,delta}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));}