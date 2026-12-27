# NINE exact checksum self-manifest restoration repair

Status: inactive source preparation; current Root and independent control reviews required.

The measured run52096908583 passed preflight and failed restoration before every Lean stage. The producer builds605 payload inventory rows, writes that inventory as SHA256SUMS.json, then archives all regular files. The old whitelist rejects this exact extra metadata member; the failed terminal did not name its rejected member.

The repair admits exactly the pinned111032-byte self-manifest and requires full byte equality, while retaining the payload whitelist, duplicate/type/path/hash/size/budget checks. Physical archive counts are606 members/106055652 bytes; the605-member payload inventory remains unchanged. Only restore_carrier changes; the controller changes only its embedded restorer byte/hash row. All nine source/audit packets,27 controller callable bodies,91 provider identities,111 legacy grafts, workflow and resources remain exact.

The source core will descend from actual retired f0f60bec443d125d7b6013701382020a04b1082a. Scope is PREPARED_INACTIVE with source/base/control identities null. Earlier source approvals and controls remain historical evidence. No Python/Lean/archive/original/native/ref action is performed by this author packet.

Reproduction: restoration_revision/reproduce.mjs. The complete serialized inputs contain saved result/outcome JSON and producer source; no terminal/log body or artifact payload. Metadata-model cases are explicitly separate from actual Python/archive execution.
