export const makeTwelveExpander = function(definition){
 const body=definition.slice(definition.indexOf(":=")+2).trim();
 return function(e,E,p,selected){const map={e,E,p,selected};return "(\n"+body.replace(/\b(e|E|p|selected)\b/g,x=>"("+map[x]+")")+"\n)";};
};
