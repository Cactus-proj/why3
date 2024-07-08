#@ use mach.asm.X86

    .text
    .globl main

main:
    xorq %rax, %rax
    add    $-1, %rax
#@ assert rax = -1
    add   $-1, %rax
#@ assert rax = -2
    xorq %rax, %rax
    dec  %rax
#@ assert rax = -1
#@ assert rax[u] = u64_max
    inc %rax
#@ assert rax = 0
#@ assert rax[u] = 0
    ret
