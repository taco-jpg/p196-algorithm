return function(){
const r=load("preparation_25_27_records"),old=load("capture_current_fence_records"),co=r["correspondence/current25-27.json"].doc,checks=[],eq=(a,b)=>C(a)===C(b),trip=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
function ok(n,v){checks.push({name:n,pass:!!v});if(!v)throw Error(n);}
for(const[k,v]of Object.entries(r))ok("whole:"+k,eq(H.pin(v.body),v.pin));
const key="controls/account-and-render.bootstrap.fixed.py",a=old[key].body,b=r[key].body,d=[];
for(let i=0;i<Math.max(a.length,b.length);i++)if(a[i]!==b[i])d.push({offset:i,before:a[i],after:b[i]});
ok("two-digits",eq(d,[{offset:506,before:"4",after:"5"},{offset:527,before:"6",after:"7"}]));
ok("literal-function-tail",a.slice(a.indexOf("\ndef "))===b.slice(b.indexOf("\ndef ")));
ok("46-functions-one-class",(b.match(/^def /gm)||[]).length===46&&(b.match(/^class /gm)||[]).length===1);
ok("current25-27",b.includes("ASSEMBLY_FENCE = 25\nTRANSPORT_FENCE = 27\n"));
for(const k of [".github/workflows/union-accounting.template.yml","controls/activation.template.json","templates/bootstrap-source-review.template.json","templates/input-review.template.json","tests/test_preparation_mode.py","reused/original-account-bootstrap.py","reused/worker.complete-packet.json","evidence/inventory-bound.json","evidence/hash-helper.js"])ok("unchanged:"+k,r[k].body===old[k].body&&eq(r[k].pin,old[k].pin));
ok("historical20",(r["tests/test_preparation_mode.py"].body.match(/^    def test_/gm)||[]).length===20);
ok("exact-fixed-fit",r["fit/current-fixed-input-fit.json"].body===load("preparation_fixed_fit_previously_accepted").body);
ok("fit-note",r["fit/Root-fit-selector-note.json"].body===load("preparation_current_fit_selector_note").body);
const paths=[key,"runtime-contract.json","templates/instantiation.recipe.json","source-manifest.json"];let n=0;
function apply(s,ops){let out="",p=0;for(const x of ops){ok("span:"+x.offset_utf16,x.offset_utf16>=p&&s.slice(x.offset_utf16,x.offset_utf16+x.preimage.length)===x.preimage);out+=s.slice(p,x.offset_utf16)+x.replacement;p=x.offset_utf16+x.preimage.length;}return out+s.slice(p);}
ok("four-pairs",co.pairs.length===4);
co.pairs.forEach((p,i)=>{ok("before:"+paths[i],p.before.complete_utf8===old[paths[i]].body&&eq(trip(p.before),old[paths[i]].pin));ok("after:"+paths[i],p.after.complete_utf8===r[paths[i]].body&&eq(trip(p.after),r[paths[i]].pin));ok("forward:"+paths[i],apply(p.before.complete_utf8,p.forward)===p.after.complete_utf8);ok("inverse:"+paths[i],apply(p.after.complete_utf8,p.inverse)===p.before.complete_utf8);n+=p.forward.length;});
ok("51-each-direction",n===51&&co.pairs.reduce((v,p)=>v+p.inverse.length,0)===51);
for(const k of paths.slice(1)){const x=r[k].doc;ok("owner:"+k,x.focused_capture_retention_successor.fixed.assembly_fence===25&&x.focused_capture_retention_successor.fixed.transport_fence===27);ok("fit:"+k,eq(x.focused_capture_retention_successor.fixed.fit,r["fit/current-fixed-input-fit.json"].pin));ok("preserved-history:"+k,!!x.preserved_ownership_24_26&&x.current_ownership_successor.predecessor_complete_source.git_blob===load("capture_current_fence_SOURCE").pin.git_blob);}
for(const[k,v]of Object.entries(r["source-manifest.json"].doc.files||{}))if(r[k])ok("manifest:"+k,eq(trip(v),r[k].pin));
return {schema:"p196.preparation-current25-27.root-independent-source-review.v1",status:"PASS_FINITE_SOURCE_ONLY",reviewer_task:"/root",author_task:"/root/prior_migration_review",source:load("preparation_25_27_SOURCE").pin,index:load("preparation_25_27_index").pin,bootstrap:r[key].pin,correspondence:r["correspondence/current25-27.json"].pin,accepted_predecessor:load("capture_current_fence_SOURCE").pin,accepted_predecessor_review:r["review/accepted24-26-independent.json"].pin,checks,exact_changes:d,qualification:"Independent Root comparison authenticates complete current records and inverses, only two production ownership digits, literal46 functions/one class, workflow, three inactive templates,14-file worker and its20+16 suites, and already selected4f8 fit. Historical fixture20 execution remains exactde704 only. No Python execution, current runtime, authority, INPUT, controller or mathematical acceptance is claimed.",actual_python:null,controller:null,authority:null};
};