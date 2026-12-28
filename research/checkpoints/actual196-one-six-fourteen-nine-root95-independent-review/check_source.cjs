"use strict";
module.exports=function(I,H){
const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const f=Object.fromEntries(I.refs.map(r=>[r.id,r])),J=k=>JSON.parse(f[k].content);
const S=f.source.content,O=f.originalSource.content,A=f.audit.content,B=J("api"),OB=J("originalApi"),DELTA=J("delta");
for(const r of I.refs)ck("whole input:"+r.id,eq(H(r.content),pin(r))&&r.returned_git_blob===r.git_blob);
const scan=s=>[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)].map(m=>({name:m[3],private:!!m[1],kind:m[2],at:m.index,headerAt:m.index+m[0].length}));
const ds=scan(S),os=scan(O);
const block=(s,name)=>{const rows=scan(s),i=rows.findIndex(x=>x.name===name);if(i<0)throw Error("missing declaration "+name);return{start:rows[i].at,end:rows[i+1]?.at??s.indexOf("\nend ",rows[i].at),row:rows[i]};};
const rawType=(s,name)=>{const r=scan(s).find(x=>x.name===name),end=s.indexOf(":=",r.headerAt);return s.slice(r.headerAt,end);};
const head=(s,name)=>{const b=block(s,name);return s.slice(b.start,s.indexOf(":=",b.start));};
const binderInfo=raw=>{let t=raw.trimStart(),names=[];while(t[0]==="("){let n=1,i=1;for(;i<t.length&&n;i++){if(t[i]==="(")n++;else if(t[i]===")")n--;}if(n)throw Error("unbalanced header");const b=t.slice(1,i-1),colon=b.indexOf(":");if(colon<0)throw Error("binder colon");names.push(...b.slice(0,colon).trim().split(/\s+/));t=t.slice(i).trimStart();}if(t[0]!==":")throw Error("result colon");return{names,result:t.slice(1).trim()};};
ck("51 declarations and7 public",ds.length===51&&ds.filter(d=>!d.private).length===7&&eq(ds.map(d=>[d.name,d.private,d.kind]),os.map(d=>[d.name,d.private,d.kind])));
ck("current source pin",eq(H(S),pin(B.source))&&B.source.commit==="9d28f7a30b02e79cc561e4b553d6ed5259167cd4");
ck("literal original audit",eq(H(A),pin(B.audit))&&B.audit.commit==="c98210b57c7b59cdc626d7214853231d6beef793");
ck("14 exact repair frames",DELTA.frames.length===14&&DELTA.source_byte_delta===556);
let forward=O;
for(const x of DELTA.frames){const b=block(forward,x.declaration),old=forward.slice(b.start,b.end);ck("one scoped repair:"+x.id,old.split(x.before).length===2&&eq(H(x.before),x.before_pin)&&eq(H(x.after),x.after_pin));forward=forward.slice(0,b.start)+old.replace(x.before,x.after)+forward.slice(b.end);}
ck("whole repair forward",forward===S);
let inverse=S;
for(const x of DELTA.frames.slice().reverse()){const b=block(inverse,x.declaration),cur=inverse.slice(b.start,b.end);ck("one scoped inverse:"+x.id,cur.split(x.after).length===2);inverse=inverse.slice(0,b.start)+cur.replace(x.after,x.before)+inverse.slice(b.end);}
ck("whole repair inverse",inverse===O);
const changed=new Set(DELTA.frames.map(x=>x.declaration));
for(const d of ds){const bh=head(S,d.name),oh=head(O,d.name);ck("full header:"+d.name,d.name==="five_seven_second_scalar"?bh===oh.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)"):bh===oh);if(!changed.has(d.name)){const b=block(S,d.name),o=block(O,d.name);ck("literal unrelated declaration:"+d.name,S.slice(b.start,b.end)===O.slice(o.start,o.end));}}
const imports=S.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
ck("four imports unchanged",imports.length===4&&eq(imports,B.direct_dependencies)&&eq(imports,O.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7))));
ck("strict source options unchanged",eq(S.split("\n").filter(l=>l.startsWith("set_option ")),O.split("\n").filter(l=>l.startsWith("set_option "))));
ck("no proof holes or new axioms",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(?:axiom|constant)\s/m.test(S));
const moduleName="P196.Actual196NongrowthAdjacency.OneSixFourteenNineReturnFrontier";
const endpoints=ds.filter(d=>!d.private).map(d=>moduleName+"."+d.name);
ck("seven exact endpoint names",eq(endpoints,B.endpoints)&&B.full_type_count===7&&B.full_endpoint_count===7&&B.explicit_imported_types===7);
ck("all current origin aliases",B.source_origin===B.source.commit&&B.source_origin_commit===B.source.commit&&B.source_origin_path===B.source.path&&B.audit_origin===B.audit.commit&&B.audit_origin_commit===B.audit.commit&&B.audit_origin_path===B.audit.path);
const examples=[...A.matchAll(/^example([\s\S]*?):= by\s*\n\s*exact ([A-Za-z0-9_.']+) ([^\n]+)/gm)];
ck("seven full imported examples",examples.length===7&&eq(examples.map(x=>x[2]),endpoints));
for(const e of endpoints){
const name=e.slice(moduleName.length+1),raw=rawType(S,name),ex=examples.find(x=>x[2]===e),info=binderInfo(raw);
ck("raw public type:"+e,B.raw_public_types[e]===raw);
ck("full public type:"+e,B.full_public_types[e]===raw.trim());
ck("raw expanded audit:"+e,!!ex&&B.raw_expanded_types[e]===ex[1]);
ck("full expanded audit:"+e,!!ex&&B.full_expanded_types[e]===ex[1].trim());
ck("literal source and audit type:"+e,!!ex&&raw===ex[1]);
ck("full original type unchanged:"+e,raw===rawType(O,name)&&raw===OB.raw_public_types[e]);
ck("complete ordered binders:"+e,eq(info.names,B.argument_order[e])&&info.names.length===B.explicit_argument_counts[e]);
ck("complete exact imported application:"+e,!!ex&&eq(ex[3].trim().split(/\s+/),info.names));
}
for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("exact map coverage:"+key,eq(Object.keys(B[key]).sort(),endpoints.slice().sort()));
ck("source axiom commands",eq(S.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),endpoints));
ck("audit axiom commands",eq(A.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),endpoints));
const E=B.full_parent_extension,parent=B.raw_public_types[E.parent_endpoint],child=B.raw_public_types[E.child_endpoint];
ck("complete literal parent extension",parent===E.parent_raw_type&&child===E.child_raw_type&&parent.endsWith(E.parent_trailing_separator)&&parent.slice(0,-E.parent_trailing_separator.length)+E.appended_text===child);
ck("full parent and child byte sizes",H(parent).bytes===1139&&H(child).bytes===5455&&H(child).bytes-H(parent).bytes===4316);
const returned=binderInfo(B.raw_public_types[moduleName+".actual196_ten_five_nine_zero_return_frontier"]).result;
const sub={k:"(k-1)",W:"(W-1)",d:"p",p:"q",q:"r",r:"s"},shifted=returned.replace(/\b(k|W|d|p|q|r)\b/g,x=>sub[x]);
ck("entire earlier-return conclusion retained",returned===E.whole_return_source_conclusion&&shifted===E.whole_return_shifted_conclusion&&child.includes(shifted));
const current33=J("task33Review"),d33=J("task33Descriptor"),s33=f.task33Source.content,m33=current33.module;
ck("current accepted supplier source",eq(H(s33),pin(current33.source))&&eq(H(s33),pin(d33.carrier.members[m33+"/source"]))&&d33.status==="VERIFIED");
for(const short of ["actual196_ten_five_eighteen_impossible","actual196_ten_fourteen_eighteen_nine_impossible"]){const e=m33+"."+short;ck("current Task33 supplier full type:"+short,rawType(s33,short)===current33.raw_public_types[e]);}
ck("Task33 is an existing separate accepted object",d33.providers[m33].acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&d33.providers[m33].object.bytes===1840280&&d33.providers[m33].object.sha256==="f58a871860e2836cb7a7666963fb1e87c2de64f8d743c1afbc63436b35f94909");
ck("selected-pool gap distinguished from acceptance",!J("union133").order.includes(m33)&&I.task33_future_restore_required===true&&I.task33_replay_required===false);
const lowerSource=f.lowerSevenSource.content,lowerName="actual196_one_five_twelve_fourth_ge_seven";
const lowerType=rawType(lowerSource,lowerName),lowerInfo=binderInfo(lowerType),lowerSupplier=J("union133").providers.find(p=>p.module==="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions");
ck("accepted lower-seven source exact",eq(H(lowerSource),pin(lowerSupplier.source)));
ck("complete lower-seven supplier type",lowerType.trim().replace(/\s+/g," ")==="(k W : Nat) (d : Nat → Nat) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 5) (h2 : columnSum d W 2 = 12) : 7 ≤ columnSum d W 3");
ck("exact lower-seven supplier binders",eq(lowerInfo.names,["k","W","d","hcanon","hW","h0","h1","h2"]));
const scalarModels={one_five_thirteen_third_scalar:[],ten_five_growing_third_scalar:[]};
for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&13===(x+a)%10+(4+9*a+b)%10)scalarModels.one_five_thirteen_third_scalar.push({x,a,b,c,pass:x===9+9*b&&a<=b&&c<=b});
for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&9===(x+1)%10+(15+b)%10)scalarModels.ten_five_growing_third_scalar.push({x,b,c,pass:x===3+9*b});
ck("pending scalar one-five-thirteen complete bounded cases",scalarModels.one_five_thirteen_third_scalar.length===5&&scalarModels.one_five_thirteen_third_scalar.every(x=>x.pass));
ck("pending scalar ten-five complete bounded cases",scalarModels.ten_five_growing_third_scalar.length===4&&scalarModels.ten_five_growing_third_scalar.every(x=>x.pass));
ck("exact previously recorded fresh models",eq(scalarModels,I.residual_scalar_models));
ck("actual source core leaf",I.source_core.sha===B.source.commit&&I.source_core_leaf.sha===H(S).git_blob&&I.source_core_leaf.size===H(S).bytes);
return{schema:"p196-root95-task40-whole-current-source-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,full_endpoints:endpoints,raw_type_bytes:Object.fromEntries(endpoints.map(e=>[e,H(B.raw_public_types[e]).bytes])),argument_order:B.argument_order,explicit_argument_counts:B.explicit_argument_counts,source_declarations:51,public_endpoints:7,repair_frames:14,scalar_models:scalarModels,scalar_assignment_count:228,scalar_eligible_count:9,source_review_only:true,native_compilation:false,task33_accepted_replay:false,original196_status:"UNDECIDED"};
};
