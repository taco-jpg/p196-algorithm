return (function(label,before,after,stages,H){
 let observed=before;
 for(const s of stages){
  if(H.pin(observed).git_blob!==s.before_identity.git_blob||observed.slice(s.offset_utf16,s.offset_utf16+s.before.length)!==s.before)throw Error("forward "+label);
  observed=observed.slice(0,s.offset_utf16)+s.after+observed.slice(s.offset_utf16+s.before.length);
  if(H.pin(observed).git_blob!==s.after_identity.git_blob)throw Error("forward identity "+label);
 }
 if(observed!==after)throw Error("whole after "+label);
 for(const s of [...stages].reverse()){
  if(observed.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error("inverse "+label);
  observed=observed.slice(0,s.offset_utf16)+s.before+observed.slice(s.offset_utf16+s.after.length);
 }
 if(observed!==before)throw Error("whole inverse "+label);
 return{label,before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(after),complete_utf8:after},
  forward:{offset_unit:"UTF16 code units; UTF8 offsets separately authenticated",stages},
  inverse:{instructions:"Apply forward stages in reverse order, at the same stage-local offset_utf16, replacing each exact after string by its before string. Authenticate each whole intermediate and final body.",stage_count:stages.length},
  independent_runtime_result:null};
});
