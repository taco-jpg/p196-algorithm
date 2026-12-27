function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
function block(s,m){const p=s.indexOf(m),z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);if(p<0)throw Error(m);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
const ns="P196.Direct196Nongrowth."+I.module,options="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
const helpers=I.helper_names.map(n=>block(I.parent.source.raw,"private theorem "+n)).join("\n\n");
const source="import P196.Direct196Nongrowth.GroupThreeTenElevenMatchedFollowing\n\n/-! SOURCE_ONLY_UNCOMPILED. Whole matched28 retained; a necessary adjacent-column correlation. -/\n"+options+"\nnamespace "+ns+"\n\n"+helpers+"\n\ntheorem "+I.endpoint+"\n    "+I.domain+" :\n    "+I.result+" := "+I.proof+"\n#print axioms "+I.endpoint+"\n\nend "+ns+"\n";
const args="m k j c b f N hm hk hj hc hb hRoom hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hLow hBack hMatched hExit hTenEleven";
const audit="import "+ns+"\n\n"+options+"\nnamespace P196.Audit."+I.module+"\n\ntheorem full_type\n    "+I.domain+" :\n    "+I.result+" := by\n  exact "+ns+"."+I.endpoint+" "+args+"\n\n#print axioms full_type\n\nend P196.Audit."+I.module+"\n";
const metadata=JSON.stringify({status:I.status,module:ns,endpoints:[{name:I.endpoint,arguments:28,source:pin(source),audit:pin(audit)}],parent:I.parent.source.pin,parent_status:I.parent_status,native:0},null,2)+"\n";
return{source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},metadata:{raw:metadata,pin:pin(metadata)}};
}