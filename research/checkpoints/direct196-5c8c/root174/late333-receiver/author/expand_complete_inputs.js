
function expandCompleteInputs(B) {
 if(B.schema!=="p196.late333.receiver.lossless-complete-input-container.v1")throw Error("Wrong complete-input container schema");
 const C={...B.candidate_primary},delta=JSON.parse(C["EXACT_CONTROL_DELTA.json"]),D={...B.donor_static};
 for(const row of delta.data_changes){C[row.selected_path]=row.after;D[row.donor_key]=row.before;}
 for(const row of delta.code_edits){let b=C[row.selected_path];for(const e of [...row.edits].reverse()){if(b.split(e.after).length-1!==e.occurrences)throw Error("Inverse occurrence:"+e.label);b=b.split(e.after).join(e.before);}D[row.donor_key]=b;}
 D.registry=C["ACCEPTED1038.json"];D.ledger=C["CONSUMED710.json"];D.stdlib=C["STANDARD_LIBRARY_PINS.json"];
 function ordered(obj,keys){if(Object.keys(obj).length!==keys.length||new Set(keys).size!==keys.length||keys.some(k=>!Object.hasOwn(obj,k)))throw Error("Input key inventory mismatch");return Object.fromEntries(keys.map(k=>[k,obj[k]]));}
 const I={...B.common,candidate:ordered(C,B.key_orders.candidate),donor:ordered(D,B.key_orders.donor)};
 return ordered(I,B.key_orders.input);
}
return expandCompleteInputs(B);
