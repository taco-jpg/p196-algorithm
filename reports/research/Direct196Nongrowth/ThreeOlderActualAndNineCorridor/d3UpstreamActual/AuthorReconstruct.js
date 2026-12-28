
const {H}=new Function(utilities+"return{H};")();
const raws={};
for(const row of layout.raw_inputs){const raw=files[row.path];if(typeof raw!=="string"||JSON.stringify(H.textPin(raw))!==JSON.stringify(row.pin))throw Error("raw input "+row.key);raws[row.key]=raw;}
const b=layout.base;
const input={schema:b.schema,raws,pins:b.pins,oldModule:b.oldModule,oldEndpoint:b.oldEndpoint,selected:b.selected,parentReview:b.parentReview,supplierReview:b.supplierReview,history:b.history};
if(JSON.stringify(H.textPin(JSON.stringify(input,null,2)+"\n"))!==JSON.stringify(layout.whole))throw Error("complete reconstructed input");
return input;
