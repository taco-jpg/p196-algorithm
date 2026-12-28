return (function(input){
 const occurrences=input.source.split(input.old_row).length-1;
 if(occurrences!==1)throw Error("row_11 occurrence count");
 const inserted=input.helper+"\n"+input.new_row;
 const source=input.source.replace(input.old_row,inserted);
 if(source.replace(inserted,input.old_row)!==input.source)throw Error("exact source inverse");
 return {source,audit:input.audit};
})(input);