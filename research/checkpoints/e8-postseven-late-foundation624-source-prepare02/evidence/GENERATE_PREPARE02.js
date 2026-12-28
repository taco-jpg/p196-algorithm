(function generatePostLate02(I,G){
const clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n",mk=x=>{const text=typeof x==="string"?x:J(x);return{pin:G.textPin(text),text,...(typeof x==="string"?{}:{value:x})}};
const oldSlug="e8-postseven-late-foundation624-source-prepare01",slug="e8-postseven-late-foundation624-source-prepare02";
const substitutions=[[oldSlug,slug],["e8_postseven_late_foundation624_source_prepare01_v1","e8_postseven_late_foundation624_source_prepare02_v1"],["postseven_late_foundation62401","postseven_late_foundation62402"],["e8-native-source/e8-postseven-late-foundation624-01","e8-native-source/e8-postseven-late-foundation624-02"]];
const rename=s=>{for(const[a,b]of substitutions)s=s.split(a).join(b);return s},renamed=o=>JSON.parse(rename(JSON.stringify(o)));
const cp="research/checkpoints/"+slug,dir="research/ci/e8_postseven_late_foundation624_source_prepare02_v1",branch="research/"+slug,wf=".github/workflows/research-"+slug+".yml";
const historical={role:"unchanged_historical_after622_c458",path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py",control_path:dir+"/fixed_input/intake_after_scalar_moving622_c458_history.py",sha256:I.historical.pin.sha256,bytes:I.historical.pin.bytes};
if(I.historical.pin.git_blob!=="c45838dcea434ff52728e78acfd5a5039999550d"||historical.sha256!=="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"||historical.bytes!==78898)throw Error("historical pin");
const outer=renamed(I.outer.value),proof=renamed(I.proof.value),stat=renamed(I.static.value),stage=outer.staging;
if(stage.source_control_bindings.length!==7||proof.support_files.length!==28)throw Error("baseline counts");
stage.source_control_bindings.push(historical);stage.fresh_write_count=32;
proof.support_files.push({path:historical.path,sha256:historical.sha256,bytes:historical.bytes});
proof.postseven_late_foundation624_staging.source_control_installations=clone(stage.source_control_bindings);
const proofFile=mk(proof);
stage.proof_plan={path:cp+"/bundle/proof_plan.json",sha256:proofFile.pin.sha256,bytes:proofFile.pin.bytes};
const proofRow=stat.bundle_files.find(x=>x.path==="bundle/proof_plan.json");
Object.assign(proofRow,{sha256:proofFile.pin.sha256,bytes:proofFile.pin.bytes});stat.bundle_bytes=stat.bundle_files.reduce((n,x)=>n+x.bytes,0);
const staticFile=mk(stat);stage.static_inputs={path:dir+"/STATIC_FILES.json",sha256:staticFile.pin.sha256,bytes:staticFile.pin.bytes};
const py=v=>v===null?"None":v===true?"True":v===false?"False":Array.isArray(v)?"["+v.map(py).join(", ")+"]":typeof v==="object"?"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}":JSON.stringify(v);
const operations=[];
function replaceAllExact(text,before,after,label,required=true){const starts=[];for(let p=text.indexOf(before);p>=0;p=text.indexOf(before,p+before.length))starts.push(p);if(required&&!starts.length)throw Error("missing "+label);if(!starts.length)return text;const record={label,before,after,old_positions:starts,new_positions:starts.map((p,i)=>p+i*(after.length-before.length))};operations.push(record);for(const p of [...starts].reverse())text=text.slice(0,p)+after+text.slice(p+before.length);return text;}
let driver=I.driver.text;
for(const [a,b]of substitutions)driver=replaceAllExact(driver,a,b,"version identity "+a,false);
function constant(name,value){const re=new RegExp("^"+name+" = .*\\n","m"),m=driver.match(re);if(!m)throw Error("constant "+name);driver=replaceAllExact(driver,m[0],name+" = "+py(value)+"\n","complete constant "+name);}
constant("STAGING",stage);constant("SOURCE_CONTROL_BINDINGS",stage.source_control_bindings);constant("STATIC_INPUTS",stage.static_inputs);constant("BUNDLE_BINDINGS",stat.bundle_files);
driver=replaceAllExact(driver,"len(SOURCE_CONTROL_BINDINGS) == 7","len(SOURCE_CONTROL_BINDINGS) == 8","complete installed control count");
driver=replaceAllExact(driver,'len({item["path"] for item in SOURCE_CONTROL_BINDINGS}) == 7','len({item["path"] for item in SOURCE_CONTROL_BINDINGS}) == 8',"unique installed control count");
driver=replaceAllExact(driver,'STAGING["fresh_write_count"] == 31','STAGING["fresh_write_count"] == 32',"complete write count");
const driverFile=mk(driver);outer.runner={path:dir+"/hosted_primitive_two_prepare.py",sha256:driverFile.pin.sha256,bytes:driverFile.pin.bytes};const outerFile=mk(outer);
let workflow=rename(I.workflow.text).split(I.outer.pin.sha256).join(outerFile.pin.sha256);
const oldSparse=workflow.match(/(?<=          sparse-checkout: \|\n)(?:            \/.*\n)+/)[0];
const paths=oldSparse.trimEnd().split("\n").map(x=>x.trim().slice(1));paths.push(historical.control_path);paths.sort();if(new Set(paths).size!==125||paths.length!==125)throw Error("checkout selectors");
workflow=workflow.replace(oldSparse,paths.map(p=>"            /"+p+"\n").join(""));
const fallback="            "+String.fromCharCode(36)+"{{ github.workspace }}/e8-postseven-late-foundation624-checkout/"+historical.path+"\n";
const needle="      - name: Record actual archive identity and source preparation outcome\n";
if(!workflow.includes(needle))throw Error("fallback insertion");workflow=workflow.replace(needle,fallback+needle);
const workflowFile=mk(workflow);
let reversed=driver;for(const op of [...operations].reverse())for(const p of [...op.new_positions].reverse()){if(reversed.slice(p,p+op.after.length)!==op.after)throw Error("inverse region "+op.label);reversed=reversed.slice(0,p)+op.before+reversed.slice(p+op.after.length);}
if(reversed!==I.driver.text)throw Error("full driver inverse");
const checkout=renamed(I.checkout.value);
checkout.path_count=125;checkout.current_count+=1;
const pins=new Map([[wf,workflowFile.pin],[dir+"/hosted_primitive_two_prepare.py",driverFile.pin],[dir+"/plan.json",outerFile.pin],[dir+"/STATIC_FILES.json",staticFile.pin],[cp+"/bundle/proof_plan.json",proofFile.pin]]);
checkout.exact_paths=paths;checkout.parent_commit="e46bcbb9418d402b3a57fd15c2abf9d7b1104299";checkout.parent_tree="2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601";checkout.status="EXACT_DECLARED_SELECTORS_REQUIRING_CURRENT_CANONICAL_BINDING";checkout.prior_checkout=I.checkout.pin;for(const key of ["inherited","graft"])for(const r of checkout[key])delete r.resolution;for(const row of checkout.current)if(pins.has(row.path))Object.assign(row,pins.get(row.path));const template=checkout.current.find(r=>r.path===dir+"/fixed_input/intake_after_scalar_moving622_v1.py");if(!template)throw Error("helper row");checkout.current.push({...clone(template),path:historical.control_path,...I.historical.pin,role:"unchanged_historical_c458",opaque:false});checkout.current.sort((a,b)=>a.path.localeCompare(b.path));
return{config:{slug,cp,dir,branch,workflow:wf,parent:"e46bcbb9418d402b3a57fd15c2abf9d7b1104299",parent_tree:"2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601"},historical,driver:driverFile,outer:outerFile,static:staticFile,proof:proofFile,workflow:workflowFile,checkout:mk(checkout),inverse:{baseline_driver:I.driver.pin,current_driver:driverFile.pin,operations,exact_roundtrip:true,source_bytes_changed:0,unchanged_current_validator:I.current.pin,unchanged_historical_provider:I.historical.pin,public_types_changed:0,proof_limits_changed:0},paths};
})
