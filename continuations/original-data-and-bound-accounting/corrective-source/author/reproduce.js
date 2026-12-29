return function(X){
const H=new Function(X.hash_code)();
const source=JSON.parse(X.predecessor_SOURCE);
if(H.pin(X.predecessor_SOURCE).git_blob!==X.refs.source.git_blob)throw Error("Predecessor SOURCE identity");
const old=Object.fromEntries(source.records.map(r=>[r.path,{identity:r.identity,text:r.complete_utf8}]));
for(const [path,r]of Object.entries(old)){const p=H.pin(r.text);if(p.git_blob!==r.identity.git_blob||p.bytes!==r.identity.bytes||p.sha256!==r.identity.sha256)throw Error("Predecessor record "+path);}
const exec=new Function(X.executable_builder)()(H,old);
const full=new Function(X.metadata_builder)()(H,old,exec,X.refs);
const result=new Function(X.source_checker)()(H,old,full,X.refs);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(X.expected_result)))throw Error("Exact current source results differ");
for(const[path,pin]of Object.entries(X.selected_current_records)){const got=full.records[path]?.identity;if(!got||got.git_blob!==pin.git_blob||got.bytes!==pin.bytes||got.sha256!==pin.sha256)throw Error("Selected current output "+path);}
return{status:"PASS_EXACT_JS_SOURCE_REPRODUCTION",checks:result.passed,qualified_models:result.models_passed,full,result,actual_Python:null};
};