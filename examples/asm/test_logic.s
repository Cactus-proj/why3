#@ use mach.asm.X86

    .text
    .globl main

main: 
    xorq %rax, %rax
#@ assert  true
#@ assert true -> true
#@ assert false -> false -> true
#@ assert false -> false -> false
#@ assert (1 = 1) -> true
#@ assert not (1 = 1) <-> false
#@ assert (1 = 1) <-> true
#@ assert (1 = 1)
    ret
