function buildSixRowsLowCarryPersistence(files) {
 const old=files['parent/NormalSixteenSixRowsFutureCut.lean'],oldAudit=files['parent/NormalSixteenSixRowsFutureCutAudit.lean'],proof=files['NEW_ACTUAL_HISTORY_PROOF.lean.txt'],iface=JSON.parse(files['PUBLIC_INTERFACES.json']);
 const module='NormalSixteenSixRowsLowCarryPersistence',endpoint='same_u26_nine_one_nine_six_rows_low_carry',previous='same_u26_nine_one_nine_six_rows_future_cut';
 function decl(text,name){const m=new RegExp('^(?:private )?(?:theorem|def) '+name+'\\b','m').exec(text);if(!m)throw Error(name);const after=text.slice(m.index+m[0].length),next=/^(?:private )?(?:theorem|def) |^#print axioms /m.exec(after);if(!next)throw Error(name);return text.slice(m.index,m.index+m[0].length+next.index);}
 const start=old.indexOf('theorem '+previous),end=old.indexOf(':= by',start),header=old.slice(start,end),colon=header.indexOf(' :\n'),binders=header.slice(0,colon).replace(previous,endpoint),parentResult=header.slice(colon+3);
 const a=oldAudit.indexOf('theorem literal_'+previous),b=oldAudit.indexOf(' :=\n',a),literal=oldAudit.slice(a,b),c=literal.indexOf(' :\n'),litBinders=literal.slice(0,c).replace('literal_'+previous,'literal_'+endpoint),literalParent=literal.slice(c+3);
 let prefix=old.slice(0,old.indexOf('private theorem row_bit')).replace('import NormalSixteenUpperFourSixteenExclusion\nimport FutureNineGlobalCuts','import NormalSixteenSixRowsFutureCut').replace('namespace P196.Research.NormalSixteenSixRowsFutureCut','namespace P196.Research.'+module);
 prefix+='open P196.Research.NormalSixteenSixRowsFutureCut\n\n';
 const source=prefix+['row_low','four_selected_row'].map(n=>decl(old,n)).join('')+binders+' :\n  (\n'+parentResult+'\n  ) ∧ ('+iface.appended_conclusion+') := by\n'+proof+'\n#print axioms '+endpoint+'\nend P196.Research.'+module+'\n';
 const ap=prefix.replace('import NormalSixteenSixRowsFutureCut','import '+module).replace('namespace P196.Research.'+module,'namespace P196.Research.'+module+'Audit')+'open P196.Research.'+module+'\n\n';
 const audit=ap+litBinders+' :\n  (\n'+literalParent+'\n  ) ∧ ('+iface.appended_conclusion+') :=\n  P196.Research.'+module+'.'+endpoint+' '+iface.actual51_arguments.join(' ')+'\n\n#print axioms literal_'+endpoint+'\nend P196.Research.'+module+'Audit\n';
 return {source,audit,parentResult,literalParent,binders,litBinders};
}
