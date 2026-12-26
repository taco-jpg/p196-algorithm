export function reviewRepair(i,H){
const q=[],ck=(n,v)=>q.push({name:n,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),lines=(s,re)=>Array.from(s.matchAll(re));
const s=i.current_source.content,a=i.current_audit.content,o=i.prior_source.content,r=JSON.parse(i.prior_review.content),m=r.module,ep=r.endpoints;
for(const k of ["current_source","current_audit","prior_source","prior_audit","prior_review"]){const p=H(i[k].content);ck(k+" complete hash",eq(p,i[k].pin));}
ck("prior genuine standard PASS",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.blockers.length===0&&!r.native_acceptance);
ck("prior source binding",(r.source.git_blob||r.source.git_blob_sha1)===i.prior_source.pin.git_blob&&r.source.sha256===i.prior_source.pin.sha256&&r.source.commit===i.prior_source.commit);
ck("prior audit binding",(r.audit.git_blob||r.audit.git_blob_sha1)===i.prior_audit.pin.git_blob&&r.audit.sha256===i.prior_audit.pin.sha256&&r.audit.commit===i.prior_audit.commit);
ck("current pair exact",i.current_source.commit===i.current_audit.commit);
ck("one old occurrence",o.split(i.before).length===2);ck("one new occurrence",s.split(i.after).length===2);
ck("whole forward",o.replace(i.before,i.after)===s);ck("whole inverse",s.replace(i.after,i.before)===o);
ck("minus58 bytes",i.current_source.pin.bytes===i.prior_source.pin.bytes-58);ck("whole audit unchanged",a===i.prior_audit.content);
function decls(t){const z=lines(t,/^(private\s+)?(theorem|def|lemma|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_']*)/gm);return z.map((x,n)=>{const end=n+1<z.length?z[n+1].index:t.length,at=t.indexOf(":=",x.index+x[0].length);return {name:x[3],private:!!x[1],kind:x[2],type:t.slice(x.index+x[0].length,at),header:t.slice(x.index,at+2),span:t.slice(x.index,end)};});}
const d=decls(s),od=decls(o);
ck("all declarations/order preserved",eq(d.map(x=>[x.name,x.kind,x.private]),od.map(x=>[x.name,x.kind,x.private])));
ck("all signatures exact",d.every((x,n)=>x.header===od[n]?.header));
ck("sole changed private proof",eq(d.filter((x,n)=>x.span!==od[n]?.span).map(x=>x.name),["growing_outer_at_most_ten"]));
ck("all public bodies exact",d.filter(x=>!x.private).every(x=>x.span===od.find(y=>y.name===x.name)?.span));
for(const [n,re]of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["namespace",/^(namespace|end) .+$/gm]])ck(n+" exact",eq(lines(s,re).map(x=>x[0]),lines(o,re).map(x=>x[0])));
const sp=lines(s,/^#print axioms\s+(\S+)\s*$/gm),ap=lines(a,/^#print axioms\s+(\S+)\s*$/gm);
ck("source axiom endpoints",eq(sp.map(x=>x[1]),ep));ck("audit axiom endpoints",eq(ap.map(x=>x[1]),ep));
ck("prints inside namespace",sp.every(x=>x.index>s.indexOf("namespace "+m)&&x.index<s.lastIndexOf("end "+m)));
ck("audit import",eq(lines(a,/^import\s+(\S+)\s*$/gm).map(x=>x[1]),[m]));
ck("public order",eq(d.filter(x=>!x.private&&x.kind==="theorem").map(x=>m+"."+x.name),ep));
ck("no holes/axioms/unsafe evaluator",!/\b(sorry|admit|sorryAx|native_decide)\b|^\s*(axiom|unsafe|opaque)\s/m.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ck("explicit carry recurrence",i.after.includes("have ht : carry p 1 = p 0 / 10 := by\n    simp only [carry, Nat.add_zero]"));
ck("same outer equation/final omega",i.after.startsWith("  have he := next_column_overflow_outer p L ha.1 hg\n")&&i.after.endsWith("\n  omega"));
const examples=lines(a,/^example\b/gm),maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},audit_applications:{},raw_type_equality_by_endpoint:{}};
ck("full audit example count",examples.length===ep.length);
function args(t){let p=0,out=[];while(p<t.length){while(p<t.length&&/\s/.test(t[p]))p++;if(t[p]!=="(")break;let e=p+1,b=1;while(e<t.length&&b){if(t[e]==="(")b++;if(t[e]===")")b--;e++;}if(b)throw Error("binder");out.push(...t.slice(p+1,e-1).split(":")[0].trim().split(/\s+/));p=e;}return out;}
ep.forEach((f,n)=>{const x=d.find(z=>m+"."+z.name===f),start=examples[n].index+7,at=a.indexOf(":=",start),raw=a.slice(start,at),end=n+1<examples.length?examples[n+1].index:a.length,body=a.slice(at+2,end),pos=body.indexOf(f),tail=body.slice(pos+f.length).split("#print")[0].trim(),av=tail.split(/\s+/),pv=args(x.type);
maps.full_public_types[f]=x.type.trim();maps.full_expanded_types[f]=raw.trim();maps.raw_public_types[f]=x.type;maps.raw_expanded_types[f]=raw;maps.argument_order[f]=pv;maps.explicit_argument_counts[f]=pv.length;maps.audit_applications[f]={arguments:av,body:body.trim()};maps.raw_type_equality_by_endpoint[f]=x.type===raw;
ck(f+" prior full type",x.type.trim()===r.full_public_types[f]);ck(f+" prior full audit",raw.trim()===r.full_expanded_types[f]);ck(f+" type/audit trim equality",x.type.trim()===raw.trim());ck(f+" callers",eq(pv,r.argument_order[f]));ck(f+" audit application",pos>=0&&eq(av,pv));ck(f+" caller count",pv.length===r.explicit_argument_counts[f]);ck(f+" current author full maps",i.authored_types.full_public_types[f]===x.type.trim()&&i.authored_types.full_expanded_types[f]===raw.trim());});
return {module:m,endpoints:ep,...maps,source_axiom_commands:sp.map(x=>x[1]),audit_axiom_commands:ap.map(x=>x[1]),declaration_count:d.length,checks:q,checks_passed:q.filter(x=>x.pass).length,checks_failed:q.filter(x=>!x.pass).length,blockers:q.filter(x=>!x.pass)};
}