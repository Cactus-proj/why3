#@ use mach.asm.x86

    .text
    .globl main

main:
    xor %rax, %rax
#@ assert true -> false 
#@ assert true <-> true
#@ assert if false then false else true
#@ assert if true then true
#@ assert (1 = 1) && (1 + 1 = 2) 
#@ assert false || true
    ret
    