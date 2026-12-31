return function(X){
const H=new Function(X.integrity)(),clone=x=>JSON.parse(JSON.stringify(x));
const S=clone(X.selection),G=clone(X.guard),C=clone(X.config),M=clone(X.input_map);
const packed=d=>{const body=JSON.stringify(d,null,2)+"\n";return{body,pin:H.pin(body),data:d};};
if(S.status!=="DISABLED_PENDING_DISTINCT_QUEUE_REVIEW"||G.status!=="DISABLED_PENDING_DISTINCT_FIXED_QUEUE_CONTROL_REVIEW"||C.status!=="DISABLED_PENDING_DISTINCT_FIXED_QUEUE_REVIEW"||M.status!=="DISABLED_PENDING_DISTINCT_FIXED_QUEUE_REVIEW")throw Error("Unexpected disabled tuple");
S.status="ROOT_FROZEN_FIXED_FIVE_QUEUE";S.execution_authorized=true;
G.status="ROOT_FROZEN_FIXED_FIVE_SOURCE_ENTRIES";G.execution_authorized=true;
const s=packed(S),g=packed(G),paths={[C.selection.path]:s.pin,[C.fresh_authority.path]:g.pin};
C.status="ROOT_FROZEN_FIXED_FIVE_QUEUE";C.execution_authorized=true;
C.selection.pin=s.pin;C.fresh_authority.pin=g.pin;
C.immutable_inputs=C.immutable_inputs.map(r=>paths[r.path]?{...r,pin:paths[r.path]}:r);
const c=packed(C);paths["CONFIG.local.json"]=c.pin;
M.status="ROOT_FROZEN_FIXED_FIVE_QUEUE";
M.files=M.files.map(r=>paths[r.path]?{...r,pin:paths[r.path]}:r);
return{selection:s,guard:g,config:c,input_map:packed(M)};
};
