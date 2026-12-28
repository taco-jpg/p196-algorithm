"use strict";
function build(input) {
  const keys=["generic","genericAudit","consumer","consumerAudit"];
  return Object.fromEntries(keys.map(k=>[k,input.bodies[k]]));
}
