function buildZ12Actual(template,digit,label){
 function once(s,a,b){if(s.split(a).length!==2)throw Error("exact fragment count: "+a.slice(0,80));return s.replace(a,b);}
 let t=template.replaceAll("Terminal21TwelfthSix","Terminal21Twelfth"+label).replaceAll("Terminal20TwelveTwelfthSix","Terminal20TwelveTwelfth"+label).replaceAll("caps_phase21_six_","caps_phase21_"+label.toLowerCase()+"_").replaceAll("caps_phase20_low_twelve_twelfth_not_six","caps_phase20_low_twelve_twelfth_not_"+label.toLowerCase()).replaceAll("branchSix","branch"+label).replaceAll("[6,7,8,9,10,11,12,13,14,15,16]","["+Array.from({length:11},(_,i)=>digit+i).join(",")+"]");
 t=once(t,"import P196.W20ScalarT240.ActualPrefixForward\n","import P196.W20ScalarT240.ActualPrefixForward\nimport P196.W20ScalarT240.Terminal20TwelveWidthFourteen\n");
 const start=t.indexOf("theorem caps_phase20_low_twelve_twelfth_not_"+label.toLowerCase());
 let pre=t.slice(0,start),body=t.slice(start);
 body=once(body,"(rows.getD (b+20) []).getD 11 0 ≠ 6 := by","(rows.getD (b+20) []).getD 11 0 ≠ "+digit+" := by");
 body=once(body,"  have hw12 := Terminal20TwelveWidthTwelve.caps_phase20_low_twelve_five_width_twelve\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5\n","  have hw14 := Terminal20TwelveWidthFourteen.caps_phase20_low_twelve_width_fourteen\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36\n  have hw13 : 13≤width := Nat.le_trans (by decide : 13≤14) hw14\n  have hw12 : 12≤width := Nat.le_trans (by decide : 12≤14) hw14\n");
 const a=body.indexOf("  have not12 :"),b=body.indexOf("  let Q (s : Nat)",a);if(a<0||b<a)throw Error("width13 region");body=body.slice(0,a)+body.slice(b);
 const c=body.indexOf("  have not13 :"),d=body.indexOf("  let u :=",c);if(c<0||d<c)throw Error("width14 region");body=body.slice(0,c)+body.slice(d);
 body=body.replaceAll("h6","h"+digit);
 body=once(body,"[12,15,9,3,3,14,2,16,15,15,9,6]","[12,15,9,3,3,14,2,16,15,15,9,"+digit+"]");
 pre=pre.replace(/private theorem width_successor_of_ne[\s\S]*?\n  omega\n\n/,"");
 t=pre+body;
 if(/\b(sorry|admit|axiom|native_decide)\b/.test(t.replace(/^#print axioms.*$/gm,"")))throw Error("forbidden proof token");
 if((t.match(/have guard\d+ :/g)||[]).length!==62)throw Error("guard count");
 return t;
}
